use super::spec::{typed, Definition, Proved, FORMAL};
use super::{plain, Flow, Node};
use crate::module::rename;
use crate::parse::Kind;
use std::collections::HashMap;
use std::fmt::Write;

fn quoted(names: &[String]) -> String {
    names.iter().map(|n| format!(" \"{n}\"")).collect()
}

impl Definition {
    pub(super) fn least(&self) -> bool {
        !self.rules.is_empty()
    }

    fn title(&self) -> &str {
        self.name.trim_start_matches("spec_")
    }

    fn any(&self) -> String {
        format!("any_{}", self.title())
    }

    fn slices(&self) -> Vec<(usize, u64)> {
        let units = self.kinds.iter().filter_map(|k| match k {
            Kind::Slice(unit) => Some(unit.stride),
            Kind::Scalar(_) => None,
        });
        self.bases().into_iter().zip(units).collect()
    }

    fn side(&self, letter: char) -> Vec<String> {
        let moved = self.moved();
        let names = (0..self.words).map(|w| match moved.contains(&w) {
            true => format!("{letter}{w}"),
            false => format!("a{w}"),
        });
        names.collect()
    }

    fn pair(&self, one: char, other: char) -> String {
        let far = self.moved().into_iter().map(|w| format!("{other}{w}"));
        quoted(&self.side(one)) + &quoted(&far.collect::<Vec<_>>())
    }

    fn alike(&self, one: char, other: char) -> Vec<String> {
        let all = self.slices().into_iter().map(|(w, unit)| {
            let end = match unit {
                1 => format!("a{}", w + 2),
                _ => format!("(a{} * {unit})", w + 2),
            };
            let at = w + 1;
            format!("(!j. j < {end} ==> {one}{w} ({one}{at} + j) = {other}{w} ({other}{at} + j))")
        });
        all.collect()
    }

    fn cell(&self, i: usize) -> String {
        let w = self.bases()[i];
        let at = w + 1;
        format!("a{w} (a{at} + j) = b{w} (b{at} + j)")
    }

    fn vars(&self) -> String {
        let types = typed(&self.kinds);
        let moved = self.moved().into_iter();
        let more = moved.map(|w| types[w].replacen("(a", "(b", 1));
        let all = types.iter().cloned().chain(more);
        all.collect::<Vec<_>>().join(" ")
    }

    fn contents(&self, name: &str) -> String {
        let [own, far] = ['a', 'b'].map(|c| self.side(c).join(" "));
        format!(
            "!{}. {} ==> ({name} {own}) = 1 ==> ({name} {far}) = 1",
            self.vars(),
            self.alike('a', 'b').join(" ==> ")
        )
    }
}

impl Flow {
    pub(super) fn given_by(&mut self, def: &mut Definition) {
        let mut reach = Vec::new();
        for (w, unit) in def.slices() {
            let len = self.term(Node::Arg(FORMAL + w + 2));
            let unit = self.constant(unit);
            reach.push((w, self.term(Node::Mul(len, unit))));
            def.lens.insert(w + 2);
        }
        def.reach = Some(reach);
    }

    fn asked(&self, def: &Definition, rule: &Proved) -> Vec<String> {
        let turn = HashMap::from([(def.name.as_str(), def.any())]);
        let all = rule.requires.iter().chain(&rule.ensures);
        all.map(|c| rename(&turn, &self.announce(c, &plain)))
            .collect()
    }

    fn laws(&self, def: &Definition) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for rule in &def.rules {
            let vars = match rule.kinds.is_empty() {
                true => String::new(),
                false => format!("!{}. ", typed(&rule.kinds).join(" ")),
            };
            let text = vars + &self.asked(def, rule).join(" ==> ");
            out.push((rule.name.replacen("lemma_", "rule_", 1), text));
        }
        if !def.slices().is_empty() {
            let name = format!("contents_{}", def.title());
            out.push((name, def.contents(&def.any())));
        }
        out
    }

    pub(super) fn meant(&self, def: &Definition) -> String {
        let (name, any, title) = (&def.name, def.any(), def.title());
        let kind = def.arrows(0);
        let laws = self.laws(def);
        let mut out = String::new();
        for (law, text) in &laws {
            writeln!(out, "define {law} ({any}:{kind}) = {text};").unwrap();
        }
        let all = laws.iter().map(|l| format!("{} {any}", l.0));
        writeln!(
            out,
            "define rules_{title} ({any}:{kind}) = {};\ndefine {name} {}= (if (!{any}. rules_{title} {any} ==> ({any} {}) = 1) then 1 else 0);",
            all.collect::<Vec<_>>().join(" /\\ "),
            def.binders(),
            def.formals().join(" "),
        )
        .unwrap();
        out
    }

    pub(super) fn closure(&self, def: &Definition) -> String {
        let (name, any, title) = (&def.name, def.any(), def.title());
        let (kind, binders) = (def.arrows(0), def.binders());
        let args = def.formals().join(" ");
        let whole = format!("(!{any}. rules_{title} {any} ==> ({any} {args}) = 1)");
        let mut out = format!(
            r#"theorem {name}_holds: !({any}:{kind}) {binders}. rules_{title} {any} ==> ({name} {args}) = 1 ==> ({any} {args}) = 1
proof
  intro; unfold_at h2 [{name}_def]
  have both "{whole} /\ 1 = 1" {{ apply if_when; assumption }}; cases both
  have all "{whole}" {{ assumption }}
  apply all; assumption
qed
theorem {name}_built: !{binders}. {whole} ==> ({name} {args}) = 1
proof intro; unfold [{name}_def]; apply take_yes {{ assumption }}; rewrite [reflexive] qed
theorem {name}_bit: !{binders}. ({name} {args}) <= 1
proof intro; rewrite [{name}_def]; apply bit_if {{ arith }} {{ arith }} qed
"#
        );
        let laws = self.laws(def);
        for (k, (law, _)) in laws.iter().enumerate() {
            writeln!(
                out,
                "theorem {name}_law_{k}: !({any}:{kind}). rules_{title} {any} ==> {law} {any}\nproof intro; unfold_at h1 [rules_{title}_def]; assumption qed"
            )
            .unwrap();
        }
        if def.slices().is_empty() {
            return out;
        }
        let [there, back] = [('a', 'b'), ('b', 'a')].map(|(x, y)| def.pair(x, y));
        let far = def.side('b').join(" ");
        let sides = def.alike('b', 'a').into_iter().enumerate();
        let sides = sides.map(|(i, text)| {
            format!("  have back{i} \"{text}\" {{ intro; have here \"{}\" {{ apply h{} >> assumption }}; rewrite [here]; rewrite [reflexive] }}\n", def.cell(i), i + 1)
        });
        write!(
            out,
            r#"theorem {name}_moves: {}
proof
  intro; apply {name}_built; intro
  have law "{}" {{ note own {name}_law_{} "{any}"; have raw "{} {any}" {{ apply own; assumption }}; unfold_at raw [{}_def]; assumption }}
  apply law{there} >> {{ assumption | {{ apply {name}_holds >> assumption }} }}
qed
theorem {name}_same: !{}. {} ==> ({name} {args}) = ({name} {far})
proof
  intro
{}  have there "({name} {args}) = 1 ==> ({name} {far}) = 1" {{ intro; apply {name}_moves{there} >> assumption }}
  have here "({name} {far}) = 1 ==> ({name} {args}) = 1" {{ intro; apply {name}_moves{back} >> assumption }}
  have one "({name} {args}) <= 1" {{ apply {name}_bit }}
  have two "({name} {far}) <= 1" {{ apply {name}_bit }}
  cases "({name} {args}) = 1"
  {{ have right "({name} {far}) = 1" {{ apply there; assumption }}; arith }}
  {{ cases "({name} {far}) = 1"
    {{ have left "({name} {args}) = 1" {{ apply here; assumption }}; arith }}
    {{ arith }} }}
qed
"#,
            def.contents(name),
            laws[laws.len() - 1].1,
            laws.len() - 1,
            laws[laws.len() - 1].0,
            laws[laws.len() - 1].0,
            def.vars(),
            def.alike('a', 'b').join(" ==> "),
            sides.collect::<String>(),
        )
        .unwrap();
        out
    }

    pub(super) fn derived(&self, (k, at): (usize, usize)) -> String {
        let def = &self.specs[k];
        let rule = &def.rules[at];
        let (name, any) = (&def.name, def.any());
        let mut out = String::new();
        for (i, c) in rule.requires.iter().enumerate() {
            let text = self.announce(c, &plain);
            writeln!(out, "  have need{i} \"{text}\" {{ assumption }}").unwrap();
        }
        let (law, text) = self.laws(def).swap_remove(at);
        writeln!(out, "  apply {name}_built; intro\n  have law \"{text}\" {{ note own {name}_law_{at} \"{any}\"; have raw \"{law} {any}\" {{ apply own; assumption }}; unfold_at raw [{law}_def]; assumption }}").unwrap();
        for (i, (text, c)) in self.asked(def, rule).iter().zip(&rule.requires).enumerate() {
            if text.contains(&any) {
                let open = if c.is_plain() { "" } else { "intro; " };
                writeln!(out, "  have own{i} \"{text}\" {{ {open}apply {name}_holds >> {{ assumption | {{ apply need{i} >> assumption }} }} }}").unwrap();
            }
        }
        let args = (0..rule.words).map(|w| format!("a{w}"));
        let args = quoted(&args.collect::<Vec<_>>());
        writeln!(out, "  apply law{args} >> assumption").unwrap();
        out
    }
}
