use crate::Res;
use pel_kernel::core::*;

fn ty(t: Ty) -> Res<&'static str> {
    Ok(match t {
        Ty::U8 | Ty::Tag(_) => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::Usize => "usize",
        Ty::I64 => "i64",
        Ty::Int => return Err("int cannot be compiled".into()),
    })
}

struct Emit<'a> {
    module: &'a Module,
    func: &'a Func,
    out: String,
}

pub fn rust(module: &Module) -> Res<String> {
    let mut out = String::from(
        "#![allow(unused, non_snake_case)]\n#![forbid(unsafe_code)]\n\
         const _: () = assert!(usize::BITS == 64);\n",
    );
    for func in &module.funcs {
        if let (true, false, Body::Trusted) = (func.public, func.ghost, &func.body) {
            out.push_str(&format!("\npub use super::trusted::{};\n", func.name));
        }
        if let (false, Body::Code(body)) = (func.ghost, &func.body) {
            let mut e = Emit { module, func, out: String::new() };
            e.function(body)?;
            out.push_str(&e.out);
        }
    }
    Ok(out)
}

impl Emit<'_> {
    fn name(&self, v: u32) -> String {
        format!("v{v}_{}", self.func.slots[v as usize].0.replace('.', "_"))
    }

    fn slot_ty(&self, v: u32) -> Ty {
        match self.func.slots[v as usize].1 {
            Slot::Int(t) | Slot::Slice(t) | Slot::MutSlice(t) => t,
        }
    }

    fn line(&mut self, depth: usize, text: &str) {
        self.out.push_str(&"    ".repeat(depth));
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn function(&mut self, body: &[Stmt]) -> Res<()> {
        let func = self.func;
        let np = func.params as usize;
        let nr = func.results as usize;
        let mut params = vec![];
        for (i, (_, slot)) in func.slots[..np].iter().enumerate() {
            let name = self.name(i as u32);
            params.push(match slot {
                Slot::Int(t) => format!("{name}: {}", ty(*t)?),
                Slot::Slice(t) => format!("{name}: &'r{} [{}]", func.regions[i], ty(*t)?),
                Slot::MutSlice(t) => format!("{name}: &mut [{}]", ty(*t)?),
            });
        }
        let mut results = String::new();
        for i in np..np + nr {
            if let Slot::Slice(_) = func.slots[i].1 {
                results.push_str(&format!("&'r{} [{}],", func.regions[i], ty(self.slot_ty(i as u32))?));
            } else {
                results.push_str(ty(self.slot_ty(i as u32))?);
                results.push(',');
            }
        }
        let mut lives: Vec<String> = vec![];
        for (i, (_, slot)) in func.slots[..np + nr].iter().enumerate() {
            let life = format!("'r{}", func.regions[i]);
            if matches!(slot, Slot::Slice(_)) && !lives.contains(&life) {
                lives.push(life);
            }
        }
        let public = if func.public { "pub " } else { "" };
        let head = format!("\n{public}fn {}<{}>({}) -> ({results}) {{", func.name, lives.join(", "), params.join(", "));
        self.line(0, &head);
        for i in np + nr..func.slots.len() {
            let (name, t) = (self.name(i as u32), ty(self.slot_ty(i as u32))?);
            let text = match func.slots[i].1 {
                Slot::Int(_) => format!("let mut {name}: {t} = 0;"),
                _ => format!("let mut {name}: &[{t}] = &[];"),
            };
            self.line(1, &text);
        }
        self.block(1, body)?;
        self.line(0, "}");
        Ok(())
    }

    fn expr(&self, e: &Expr, want: Ty) -> Res<String> {
        let to = ty(want)?;
        Ok(match e {
            Expr::Lit(n) => format!("({n}{to})"),
            Expr::Var(v) if ty(self.slot_ty(*v))? == to => self.name(*v),
            Expr::Var(v) => format!("({} as {to})", self.name(*v)),
            Expr::Len(a) => format!("({}.len() as {to})", self.name(*a)),
            Expr::Get(a, i) => format!("({}[{}] as {to})", self.name(*a), self.expr(i, Ty::Usize)?),
            Expr::Cast(t, e) => format!("({} as {to})", self.expr(e, *t)?),
            Expr::Bin(t, op, a, b) => {
                let op = match op {
                    Op::Add => "+",
                    Op::Sub => "-",
                    Op::Mul => "*",
                    Op::Div => "/",
                    Op::Mod => "%",
                };
                format!("(({} {op} {}) as {to})", self.expr(a, *t)?, self.expr(b, *t)?)
            }
        })
    }

    fn cond(&self, c: &Cond) -> Res<String> {
        Ok(match c {
            Cond::Const(b) => b.to_string(),
            Cond::Cmp(t, rel, a, b) => {
                let rel = match rel {
                    Rel::Eq => "==",
                    Rel::Ne => "!=",
                    Rel::Lt => "<",
                    Rel::Le => "<=",
                };
                format!("({} {rel} {})", self.expr(a, *t)?, self.expr(b, *t)?)
            }
            Cond::Not(a) => format!("!({})", self.cond(a)?),
            Cond::And(a, b) => format!("({} && {})", self.cond(a)?, self.cond(b)?),
            Cond::Or(a, b) => format!("({} || {})", self.cond(a)?, self.cond(b)?),
        })
    }

    fn block(&mut self, depth: usize, body: &[Stmt]) -> Res<()> {
        for s in body {
            match &s.kind {
                StmtKind::Set(v, e) => {
                    let text = format!("{} = {};", self.name(*v), self.expr(e, self.slot_ty(*v))?);
                    self.line(depth, &text);
                }
                StmtKind::SetView(v, view) => {
                    let value = match view {
                        View::Of(a) => format!("&{}[..]", self.name(*a)),
                        View::Empty => "&[]".into(),
                        View::Part(a, lo, hi) => {
                            let (lo, hi) = (self.expr(lo, Ty::Usize)?, self.expr(hi, Ty::Usize)?);
                            format!("&{}[{lo}..{hi}]", self.name(*a))
                        }
                    };
                    let text = format!("{} = {value};", self.name(*v));
                    self.line(depth, &text);
                }
                StmtKind::Store(a, i, e) => {
                    let i = self.expr(i, Ty::Usize)?;
                    let e = self.expr(e, self.slot_ty(*a))?;
                    let text = format!("{}[{i}] = {e};", self.name(*a));
                    self.line(depth, &text);
                }
                StmtKind::If(c, a, b) => {
                    let text = format!("if {} {{", self.cond(c)?);
                    self.line(depth, &text);
                    self.block(depth + 1, a)?;
                    self.line(depth, "} else {");
                    self.block(depth + 1, b)?;
                    self.line(depth, "}");
                }
                StmtKind::While(c, _, _, body) => {
                    let text = format!("while {} {{", self.cond(c)?);
                    self.line(depth, &text);
                    self.block(depth + 1, body)?;
                    self.line(depth, "}");
                }
                StmtKind::Call(res, f, args) => {
                    let callee = &self.module.funcs[*f as usize];
                    let mut parts = vec![];
                    for (a, (_, slot)) in args.iter().zip(&callee.slots) {
                        parts.push(match (a, slot) {
                            (CallArg::Val(e), Slot::Int(t)) => self.expr(e, *t)?,
                            (CallArg::Arr(a), Slot::MutSlice(_)) => format!("&mut {}[..]", self.name(*a)),
                            (CallArg::Arr(a), _) => format!("&{}[..]", self.name(*a)),
                            _ => return Err("bad call argument".into()),
                        });
                    }
                    let mut names = String::new();
                    for v in res {
                        names.push_str(&self.name(*v));
                        names.push(',');
                    }
                    let path = match &callee.body {
                        Body::Code(_) => callee.name.clone(),
                        Body::Trusted => format!("super::trusted::{}", callee.name),
                        Body::Import(_) => format!("super::{}", callee.name.replacen('.', "::", 1)),
                    };
                    let text = format!("({names}) = {path}({});", parts.join(", "));
                    self.line(depth, &text);
                }
                StmtKind::Return(values) => {
                    let mut text = String::from("return (");
                    for (i, e) in values.iter().enumerate() {
                        match e {
                            CallArg::Arr(a) => text.push_str(&format!("&{}[..]", self.name(*a))),
                            CallArg::Val(e) => {
                                let want = self.slot_ty(self.func.params + i as u32);
                                text.push_str(&self.expr(e, want)?);
                            }
                        }
                        text.push(',');
                    }
                    text.push_str(");");
                    self.line(depth, &text);
                }
                StmtKind::Assert(_) | StmtKind::Lemma(..) | StmtKind::GhostIf(..) => {}
            }
        }
        Ok(())
    }
}
