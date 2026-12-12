use crate::derive::*;
use crate::syntax::{lex, show, show_type, Parser, Tok};
use crate::tactic::{parse_cmds, Context, Goal};
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::{define, define_type, infinity_axiom, logic, select_axiom, Thm};
use pel_hol::trace::seal;

pub struct Script {
    pub ctx: Context,
    pub statements: Vec<(String, Thm, bool)>,
    pub verbose: bool,
    unproved: bool,
}

impl Script {
    pub fn new() -> Res<Script> {
        let mut s = Script { ctx: Context::new()?, statements: vec![], verbose: false, unproved: false };
        for (name, op) in [("ONE_ONE_def", "ONE_ONE"), ("ONTO_def", "ONTO")] {
            s.ctx.thms.insert(name.into(), logic(op)?);
        }
        s.ctx.thms.insert("select_ax".into(), gen_free(&select_axiom()?)?);
        s.ctx.thms.insert("infinity".into(), infinity_axiom()?);
        Ok(s)
    }

    pub fn save(&mut self, name: &str, th: &Thm, simp: bool) -> Res<()> {
        let th = &seal(th)?;
        self.admit(name, th, simp)?;
        if self.verbose {
            println!("{name}: {}", show(th.concl()));
        }
        self.statements.push((name.into(), th.clone(), simp));
        Ok(())
    }

    pub fn admit(&mut self, name: &str, th: &Thm, simp: bool) -> Res<()> {
        if self.ctx.thms.contains_key(name) {
            return Err(format!("{name} already exists"));
        }
        crate::arith::register(name, th);
        crate::compute::register(name, th);
        if simp {
            self.ctx.simpset.insert(0, th.clone());
        }
        self.ctx.thms.insert(name.into(), th.clone());
        Ok(())
    }

    pub fn load(&mut self, text: &str) -> Res<()> {
        let toks = lex(text)?;
        let mut p = Parser { toks: &toks, pos: 0 };
        let goals = std::env::var("PEL_GOALS").is_ok();
        let skips = std::env::var("PEL_SKIP_FAILED").is_ok();
        while p.peek().is_some() {
            let line = p.line();
            if goals {
                let before: Vec<&str> = text.lines().take(line.saturating_sub(1)).collect();
                crate::tactic::BEFORE.with(|b| *b.borrow_mut() = before.join("\n"));
            }
            let theorem = skips && matches!(p.peek(), Some(Tok::Id(w)) if w == "theorem");
            self.unproved = false;
            let got = self.item(&mut p).map_err(|e| match e.starts_with("line") {
                true => e,
                false => format!("line {line}: {e}"),
            });
            match got {
                Err(e) if theorem && self.unproved => {
                    eprintln!("[skipped] {}", e.lines().next().unwrap_or_default());
                    crate::auto::revive();
                }
                got => got?,
            }
        }
        Ok(())
    }

    fn item(&mut self, p: &mut Parser) -> Res<()> {
        let word = p.id()?;
        match word.as_str() {
            "theorem" => {
                let name = p.id()?;
                let simp = p.eat("[");
                if simp {
                    p.need("simp")?;
                    p.need("]")?;
                }
                p.need(":")?;
                let t = p.parse_term(&[], Some(&Type::bool()))?;
                let mut free = vec![];
                t.free_vars(&mut free);
                if !free.is_empty() {
                    let names: Vec<String> = free.iter().map(show).collect();
                    return Err(format!("{name} has free variables: {}", names.join(", ")));
                }
                p.need("proof")?;
                let cmds = parse_cmds(p, "qed")?;
                let th = self.ctx.prove(&t, &cmds).map_err(|e| format!("{name}: {e}")).inspect_err(|_| self.unproved = true)?;
                self.save(&name, &th, simp)
            }
            "define" => {
                let name = p.word()?;
                let mut text = vec![];
                let mut n = 0;
                let start = p.pos;
                while !p.at("=") {
                    if p.eat("(") {
                        let mut depth = 1;
                        while depth > 0 {
                            match p.peek() {
                                Some(Tok::Sym(s)) if s == "(" => depth += 1,
                                Some(Tok::Sym(s)) if s == ")" => depth -= 1,
                                None => return Err("unclosed parenthesis".into()),
                                _ => {}
                            }
                            p.pos += 1;
                        }
                    } else {
                        p.id()?;
                    }
                    n += 1;
                }
                let line = p.line();
                if n > 0 {
                    text.push((Tok::Sym("\\".into()), line));
                    text.extend_from_slice(&p.toks[start..p.pos]);
                    text.push((Tok::Sym(".".into()), line));
                }
                p.need("=")?;
                let begin = p.pos;
                while !p.at(";") {
                    if p.peek().is_none() {
                        return Err("expected ;".into());
                    }
                    p.pos += 1;
                }
                text.extend_from_slice(&p.toks[begin..p.pos]);
                p.need(";")?;
                let mut inner = Parser { toks: &text, pos: 0 };
                let t = inner.parse_term(&[], None)?;
                if inner.peek().is_some() {
                    return Err(format!("{name}: unexpected {:?}", inner.peek()));
                }
                self.define(&name, &t, n)
            }
            "evaluate" | "compute" => {
                let keep = word == "evaluate";
                let name = p.id()?;
                let th = if keep { p.id()? } else { String::new() };
                p.need("=")?;
                let t = p.parse_term(&[], None)?;
                p.need("[")?;
                let mut list = vec![];
                while !p.eat("]") {
                    list.push(p.id()?);
                    p.eat(",");
                }
                p.need(";")?;
                let g = Goal { asms: vec![], concl: t.clone() };
                let s = self.ctx.simplifier(&g, &list, true, false)?;
                let s = if keep && list.iter().any(|x| x.ends_with("_image_def")) {
                    s.for_image()
                } else {
                    s
                };
                let eq = s.conv(&t)?;
                let value = rhs(&eq)?;
                let def = define(&name, &value)?;
                self.save(&format!("{name}_def"), &def, false)?;
                if !keep {
                    return Ok(());
                }
                self.save(&th, &gen_free(&Thm::trans(&eq, &sym(&def)?)?)?, false)
            }
            "vectors" => crate::vectors::command(&self.ctx, p),
            "print" => {
                let name = p.id()?;
                p.need(";")?;
                let th = self.ctx.thms.get(&format!("{name}_def")).ok_or_else(|| format!("unknown definition {name}"))?;
                println!("print {name} = {}", show(&rhs(th)?));
                Ok(())
            }
            "typedef" => {
                let (name, abs, rep) = (p.id()?, p.id()?, p.id()?);
                let witness = p.id()?;
                p.need(";")?;
                let th = self.ctx.thms.get(&witness).ok_or("unknown theorem")?.clone();
                let (a, b) = define_type(&name, &abs, &rep, &th)?;
                self.save(&format!("{name}_abs_rep"), &gen_free(&a)?, false)?;
                self.save(&format!("{name}_rep_abs"), &gen_free(&b)?, false)
            }
            "specify" => {
                let (name, constant, from) = (p.id()?, p.word()?, p.id()?);
                p.need(";")?;
                let th = self.ctx.thms.get(&from).ok_or("unknown theorem")?.clone();
                self.specify(&name, &constant, &th)
            }
            "import" => crate::replay::import(self, p),
            other => crate::package::item(self, other, p),
        }
    }

    pub fn define(&mut self, name: &str, t: &Term, args: usize) -> Res<()> {
        let def = define(name, t)
            .map_err(|e| format!("{e} (type {})", show_type(t.ty())))?;
        crate::replay::remember(&def);
        let (mut th, mut vars) = (def, vec![]);
        for _ in 0..args {
            let r = rhs(&th)?;
            let Kind::Abs(hint, _) = r.kind() else { return Err("bad definition".into()) };
            let x = Term::var(hint, r.ty().dest_fun().ok_or("bad definition")?.0.clone())?;
            th = ap_thm(&th, &x)?;
            th = Thm::trans(&th, &Thm::beta(&rhs(&th)?)?)?;
            vars.push(x);
        }
        let name = match name {
            "<" => "lt",
            "<=" => "le",
            "," => "pair",
            "*" => "mult",
            other => other,
        };
        self.save(&format!("{name}_def"), &gen_all(&vars, &th)?, false)
    }

    pub fn specify(&mut self, name: &str, constant: &str, th: &Thm) -> Res<()> {
        let f = dest_unary("?", th.concl()).ok_or("specify needs an existential theorem")?;
        let x = fresh("x", f.ty().dest_fun().ok_or("specify")?.0)?;
        let pick = select(&x, &f.open(&x)?)?;
        let def = define(constant, &pick)?;
        crate::replay::remember(&def);
        let got = select_rule(th)?;
        let c = def.concl().dest_eq().ok_or("specify")?.0.clone();
        let moved = ap_term(&f, &sym(&def)?)?;
        let (l, r) = moved.concl().dest_eq().ok_or("specify")?;
        let (l, r) = (Thm::beta(l)?, Thm::beta(r)?);
        let eq = Thm::trans(&Thm::trans(&sym(&l)?, &moved)?, &r)?;
        let th = Thm::eq_mp(&eq, &got)?;
        if !th.concl().is_closed() || c != *def.concl().dest_eq().ok_or("specify")?.0 {
            return Err("specify failed".into());
        }
        self.save(name, &th, false)
    }
}
