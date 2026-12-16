use super::{post, FnDef, Res, Signature};

pub(super) struct Outputs {
    pub vars: String,
    pub frame: String,
    pub keep: String,
    pub bounds: String,
    pub witnesses: String,
    pub values: String,
    layout: String,
}

impl Outputs {
    pub fn new(g: &Signature, need: usize) -> Self {
        let mut outside = vec![format!(r"~(r 31 <= x + {need} /\ x < r 31)")];
        let mut names = vec![];
        let mut parts = vec![];
        let mut bounds = vec![];
        let mut witnesses = vec![];
        let regions = crate::owner::owners(g);
        for (i, region) in regions.iter().enumerate() {
            let name = if i == 0 { "u".into() } else { format!("u{}", i + 1) };
            let element = region.at("r", "h1", "i");
            let m = region.n + 1;
            parts.push(format!(r"(sq_len {name} = r {m} /\ (!i. i < r {m} ==> {element} = sq_at {name} i))"));
            outside.push(format!("~{}", region.range("r", "x")));
            bounds.push(format!(r#""r {0}" "r {0} + {1}""#, region.n, region.ext("r")));
            witnesses.push(format!("\"w {i}\""));
            names.push(name);
        }
        Self {
            vars: names.join(" "),
            frame: format!("(!x. {} ==> h1 x = h x)", outside.join(r" /\ ")),
            keep: crate::owner::ranges(&regions, "r", "x"),
            bounds: bounds.join(" "),
            witnesses: witnesses.join(" "),
            values: names.iter().map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(" "),
            layout: parts.join(r" /\ "),
        }
    }

    pub fn goal(&self, f: &FnDef, actual: &str, value: &str) -> Res<String> {
        let claim = post(f, &format!("{actual} {}", self.vars), value)?;
        Ok(format!(r"(?{}. {} /\ {claim})", self.vars, self.layout))
    }
}

pub(super) fn ranges_rule(label: &str, count: usize) -> String {
    let mut ranges = vec![];
    let mut params = vec![];
    let mut sides = vec![];
    for i in 0..count {
        let range = format!(r"(lo{i} <= x /\ x < hi{i})");
        params.push(format!("lo{i} hi{i}"));
        sides.push(format!(r#"{{ have y "{range}" {{ split >> assumption }}; absurd }}"#));
        ranges.push(range);
    }
    let outside = ranges.iter().map(|v| format!("~{v}")).collect::<Vec<_>>().join(r" /\ ");
    let union = ranges.join(r" \/ ");
    let vars = params.join(" ");
    let cases = sides.join("\n      ");
    format!(r#"theorem {label}_runs_in: !R W h p e n M Z r z w Q {vars} nf vf.
  meets (within p e (fetch h)) p n M Z /\ untouched W p e /\ fine r h /\ stack R W r n /\
  Z (safe R r n) (safe W r n) r h Q /\ (!x. M r x ==> {union}) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\
    (!x. ~(r 31 <= x + n /\ x < r 31) /\ {outside} ==> h1 x = h x)
proof
  intro
  have rg "!x. (M:(num -> num) -> num -> bool) r x ==> {union}" {{ assumption }}
  note run meets_runs "R" "W" "h" "p" "e" "n" "M" "Z" "r" "z" "w" "Q" "nf" "vf"
  obtain "?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\ Q (k 0) h1 /\ abi k r /\ (!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x)"
    {{ apply run >> assumption }}
  have fr "!x. ~(r 31 <= x + n /\ x < r 31) /\ ~(M:(num -> num) -> num -> bool) r x ==> h1 x = h x" {{ assumption }}
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; conjs
  {{ assumption }} {{ assumption }} {{ assumption }}
  {{ intro1; intro1; apply fr
    {{ assumption }}
    {{ intro; have in "{union}" {{ apply rg; assumption }}
      cases in
      {cases} }} }}
qed

"#)
}
