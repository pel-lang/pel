use super::*;

fn lean(g: &Goal, concl: &Term) -> Goal {
    let code = |t: &Term| {
        t.dest_eq().is_some_and(|(l, _)| match l.kind() {
            Kind::App(f, _) => matches!(f.kind(), Kind::Var(n) if &**n == "f"),
            _ => false,
        })
    };
    Goal { asms: g.asms.iter().filter(|(_, t)| !code(t)).cloned().collect(), concl: concl.clone() }
}

fn label(pc: u128, what: &str) -> String {
    let kind = match what {
        w if w.contains("assert") => 'a',
        w if w.contains("requires") => 'c',
        w if w.contains("loop invariant") => 'l',
        w if w.contains("ensures") => 'r',
        _ => ' ',
    };
    match crate::labels::line_of(pc, kind, 0) {
        Some(l) => format!("line {l}: {what}"),
        None => format!("{what} at q + {pc}"),
    }
}

impl Context {
    pub(super) fn oblige(&self, g: &Goal, concl: &Term, text: &str, pc: u128, what: &str) -> Res<Thm> {
        self.oblige_as(g, concl, text, &label(pc, what))
    }

    pub(super) fn oblige_as(&self, g: &Goal, concl: &Term, text: &str, label: &str) -> Res<Thm> {
        if !crate::labels::on() || super::sepdrive::dry() {
            return self.lscript(g, concl, text);
        }
        let cmds = parsed(text)?;
        let goal = lean(g, concl);
        crate::labels::visit(label, &goal, &cmds.commands, Some(&cmds.saved), &self.thms, &mut |given| {
            crate::labels::pass();
            match given {
                Some(c) => self.run(&goal, c),
                None => self.lscript(g, concl, text),
            }
        })
    }

    pub(super) fn oblige_ret(&self, g: &Goal, name: &str, k: Next) -> Res<Thm> {
        let pc = g.asms.iter().find_map(|(m, _)| m.strip_prefix("pr").and_then(|d| d.parse::<u128>().ok()));
        if !crate::labels::on() || super::sepdrive::dry() || pc.is_none() {
            return k(g);
        }
        let goal = lean(g, &g.concl);
        let what = format!("the ensures of {} at this return", name.trim_start_matches("pel_"));
        crate::labels::visit(&label(pc.unwrap_or(0), &what), &goal, &[], None, &self.thms, &mut |given| {
            crate::labels::pass();
            match given {
                Some(c) => self.run(&goal, c),
                None => k(g),
            }
        })
    }
}
