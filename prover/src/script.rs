use crate::derive::*;
use crate::syntax::{lex, show, show_type, Parser, Tok};
use crate::tactic::{parse_cmds, Context, Goal};
use crate::units::Units;
use crate::Res;
use pel_hol::term::{Kind, Term};
use pel_hol::thm::{define, define_type, infinity_axiom, logic, select_axiom, Thm};
use pel_hol::trace::seal;

fn byte_list(tokens: &[(Tok, usize)]) -> Option<Term> {
    let mut p = Parser { toks: tokens, pos: 0 };
    if !p.at("Byte") {
        return None;
    }
    let mut bytes = vec![];
    while p.eat("Byte") {
        let t = p.id().ok()?;
        let value = t.parse::<u8>().ok()?;
        if value.to_string() != t || !p.eat("(") {
            return None;
        }
        bytes.push(value);
    }
    if !p.eat("End") || !(0..bytes.len()).all(|_| p.eat(")")) || p.peek().is_some() {
        return None;
    }
    let cons = crate::syntax::term("Byte").ok()?;
    let mut list = crate::syntax::term("End").ok()?;
    if !matches!(cons.kind(), Kind::Const(_)) || !matches!(list.kind(), Kind::Const(_)) {
        return None;
    }
    let mut partial: [Option<Term>; 256] = std::array::from_fn(|_| None);
    for n in bytes.into_iter().rev() {
        let slot = &mut partial[n as usize];
        if slot.is_none() {
            *slot = Some(Term::app(&cons, &crate::arith::mk_numeral(n as u128).ok()?).ok()?);
        }
        list = Term::app(slot.as_ref()?, &list).ok()?;
    }
    Some(list)
}

pub(crate) type Reserved = std::sync::Arc<std::collections::BTreeSet<Box<str>>>;

pub struct Script {
    pub ctx: Context,
    pub statements: Vec<(String, Thm, bool)>,
    pub verbose: bool,
    unproved: bool,
    pub(crate) reserved: Vec<Reserved>,
    pub units: Option<Units>,
}

impl Script {
    pub fn new() -> Res<Script> {
        let mut s = Script { ctx: Context::new()?, statements: vec![], verbose: false, unproved: false, reserved: Default::default(), units: None };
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
        if let Some(units) = &mut self.units {
            units.note(name, th);
        }
        if self.verbose {
            println!("{name}: {}", show(th.concl()));
        }
        self.statements.push((name.into(), th.clone(), simp));
        Ok(())
    }

    pub fn admit(&mut self, name: &str, th: &Thm, simp: bool) -> Res<()> {
        if self.ctx.thms.contains_key(name) || self.reserved.iter().any(|names| names.contains(name)) {
            return Err(format!("{name} already exists"));
        }
        crate::arith::register(name, th);
        crate::compute::register(name, th);
        if simp {
            self.ctx.add_simp(th.clone());
        }
        self.ctx.thms.insert(name.into(), th.clone());
        Ok(())
    }

    pub fn load(&mut self, text: &str) -> Res<()> {
        let toks = lex(text)?;
        crate::resident::prepare(&toks);
        let mut p = Parser { toks: &toks, pos: 0 };
        let goals = crate::request::var("PEL_GOALS").is_ok();
        let skips = crate::request::var("PEL_SKIP_FAILED").is_ok();
        while p.peek().is_some() {
            if !p.at("theorem") && !p.at("define") {
                self.ctx.thms.complete();
            }
            self.ctx.thms.check()?;
            if !self.reserved.is_empty() && !p.at("define") {
                return Err("a signature import requires definitions".into());
            }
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
        crate::resident::finish();
        self.ctx.thms.check()
    }

    fn item(&mut self, p: &mut Parser) -> Res<()> {
        let word = p.id()?;
        match word.as_str() {
            "theorem" => {
                let name = p.id()?;
                let start = p.pos;
                let end = p.toks[start..].iter().position(|(t, _)| matches!(t, Tok::Id(w) if w == "qed"));
                let mut unit = None;
                if let (Some(units), Some(size)) = (&mut self.units, end) {
                    let end = start + size + 1;
                    let key = units.key(&p.toks[start..end], self.ctx.simp_rules());
                    if let Some(th) = units.find(&key, &name, &self.ctx.thms)? {
                        let simp = p.at("[");
                        p.pos = end;
                        self.admit(&name, &th, simp)?;
                        self.statements.push((name, th, simp));
                        return Ok(());
                    }
                    unit = Some((key, end));
                }
                let simp = p.eat("[");
                if simp {
                    p.need("simp")?;
                    p.need("]")?;
                }
                p.need(":")?;
                let t = p.statement()?;
                let mut free = vec![];
                t.free_vars(&mut free);
                if !free.is_empty() {
                    let names: Vec<String> = free.iter().map(show).collect();
                    return Err(format!("{name} has free variables: {}", names.join(", ")));
                }
                p.need("proof")?;
                let cmds = parse_cmds(p, "qed")?;
                let (reused, record) = crate::resident::begin(&name, &t, &p.toks[start..p.pos], &self.ctx)?;
                if let Some(th) = reused {
                    self.admit(&name, &th, simp)?;
                    self.statements.push((name, th, simp));
                    return Ok(());
                }
                let began = crate::stats::on().then(std::time::Instant::now);
                let unit = unit.filter(|(_, end)| *end == p.pos).map(|(key, _)| key);
                let (th, open) = self.ctx.prove_open(&t, &cmds).map_err(|e| format!("{name}: {e}")).inspect_err(|_| self.unproved = true)?;
                let result = self.save(&name, &th, simp);
                if let (Ok(()), Some(record)) = (&result, record) {
                    record.complete(&name, &self.ctx.thms, &open)?;
                }
                if let (Ok(()), Some(units), Some(key)) = (&result, &mut self.units, unit) {
                    units.learn(key, &self.ctx.thms[&name], &self.ctx.thms)?;
                }
                if let (Ok(()), Some((steps, inner, concl))) = (&result, open) {
                    let saved = self.ctx.thms.get(&name).ok_or("missing saved theorem")?;
                    self.ctx.remember(&name, saved, &steps, inner, concl);
                }
                if let Some(start) = began {
                    crate::stats::add(&format!("obligation {name}"), start.elapsed());
                }
                result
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
                let value = &p.toks[begin..p.pos];
                p.need(";")?;
                if n == 0 {
                    if let Some(t) = byte_list(value) {
                        return self.define(&name, &t, 0);
                    }
                }
                text.extend_from_slice(value);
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
                let g = Goal { asms: Default::default(), concl: t.clone() };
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

#[cfg(test)]
mod byte_tests {
    use super::*;

    #[test]
    fn byte_terms_match_the_general_parser() -> Res<()> {
        let mut script = Script::new()?;
        for text in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
            script.load(text)?;
        }
        script.load("define BIT0 n = n + n;\ndefine BIT1 n = SUC (n + n);")?;
        script.load("define End = 0;\ndefine Byte (n:num) (tail:num) = n + tail;")?;
        for n in 0..256 {
            let text = format!("Byte {n} (Byte 0 (Byte 255 (Byte {n} (End))))");
            let tokens = lex(&text)?;
            let ordinary = crate::syntax::term(&text)?;
            assert!(byte_list(&tokens).is_some_and(|t| t == ordinary));
        }
        for text in [
            "End", "Byte 00 (End)", "Byte 256 (End)", "Byte x (End)", "Byte 3 End",
            "Byte 0 (End", "Byte 0 (End))", "Byte 0 (End) x", "Byte 0 (Other)", "Byte 0 (Byte 1 (End)",
        ] {
            assert!(byte_list(&lex(text)?).is_none(), "{text}");
        }
        Ok(())
    }
}
