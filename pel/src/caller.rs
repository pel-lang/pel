use crate::lower::{signature, take_loops, Place, Signature};
use crate::direct::ident_replace;
use crate::modular::{caller, clear, declared, given, perms_of, post, take_events, take_sites, unfolds, CallSite, Event};
use crate::syntax::{FnDef, Item, Stmt, StmtKind};
use crate::Res;

fn simple(body: &[Stmt]) -> bool {
    body.iter().all(|s| match &s.kind {
        StmtKind::Break | StmtKind::Match(..) => false,
        StmtKind::While(_, _, _, b) => simple(b),
        StmtKind::If(_, a, b) => simple(a) && simple(b),
        _ => true,
    })
}

fn body_of<'a>(f: &FnDef, items: &'a [Item]) -> Option<&'a [Stmt]> {
    items.iter().find_map(|i| match i {
        Item::Fn(d) if d.name == f.name => d.body.as_deref(),
        _ => None,
    })
}

pub fn supported(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> bool {
    let Ok(f) = declared(face) else { return false };
    let Some(body) = body_of(f, items) else { return false };
    if !simple(body) {
        return false;
    }
    let _ = take_sites();
    let ok = caller(face, theirs, items).is_ok();
    ok && !take_sites().is_empty()
}

pub fn code(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> Res<String> {
    let f = declared(face)?;
    let name = format!("pel_{}", f.name);
    let text = caller(face, theirs, items)?;
    let _ = take_sites();
    let installed = format!("theorem {name}_installed");
    let blocks: Vec<&str> = text
        .split("\n\n")
        .filter(|b| {
            let t = b.trim_start();
            !t.starts_with("theorem") || t.starts_with(&installed)
        })
        .collect();
    Ok(format!("{}\n\nprint {name}_code;\n{}", blocks.join("\n\n"), crate::direct::marked(&name, "prog", &blocks)))
}

fn instrs(printed: &str) -> Vec<String> {
    printed
        .split("Cons ")
        .skip(1)
        .map(|p| {
            let p = p.trim();
            match p.strip_prefix('(') {
                Some(inner) => {
                    let mut depth = 0usize;
                    let mut end = inner.len();
                    for (i, ch) in inner.char_indices() {
                        match ch {
                            '(' => depth += 1,
                            ')' if depth == 0 => {
                                end = i;
                                break;
                            }
                            ')' => depth -= 1,
                            _ => {}
                        }
                    }
                    inner[..end].to_string()
                }
                None => p.split_whitespace().next().unwrap_or("").to_string(),
            }
        })
        .collect()
}

fn nums(ins: &str, head: &str) -> Option<Vec<u128>> {
    let mut parts = ins.split_whitespace();
    if parts.next() != Some(head) {
        return None;
    }
    parts.map(|p| p.parse().ok()).collect()
}

fn fill(template: &str, pairs: &[(&str, String)]) -> String {
    pairs.iter().fold(template.to_string(), |t, (k, v)| t.replace(&format!("@{k}@"), v))
}

struct Call {
    at: usize,
    a: Vec<usize>,
    d: usize,
}

struct Body {
    instrs: Vec<String>,
    calls: Vec<Call>,
    rets: Vec<usize>,
    heads: Vec<usize>,
    tails: Vec<usize>,
    v: usize,
    base: usize,
}

fn parse_leaf(printed: &str) -> Res<Body> {
    let all = instrs(printed);
    let n = all.len();
    if n < 2 || all[n - 1] != "Ret" {
        return Err("direct: unexpected leaf code".into());
    }
    let instrs: Vec<String> = all[..n - 1].to_vec();
    let end = 4 * instrs.len();
    let (mut rets, mut heads, mut jumps) = (vec![], vec![], vec![]);
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(v) = nums(ins, "Branch") {
            let at = 4 * i;
            if v[0] < 1 << 63 && at + v[0] as usize == end {
                rets.push(at);
            }
            if v[0] >= 1 << 63 {
                let head = at.checked_sub(((1u128 << 64) - v[0]) as usize).ok_or("direct: a jump before the code")?;
                jumps.push((head, at));
                if !heads.contains(&head) {
                    heads.push(head);
                }
            }
        }
    }
    heads.sort();
    let tails = heads.iter().map(|h| jumps.iter().filter(|j| j.0 == *h).map(|j| j.1).max().unwrap_or(*h)).collect();
    Ok(Body { instrs, calls: vec![], rets, heads, tails, v: 0, base: 0 })
}

fn parse_body(printed: &str) -> Res<Body> {
    let all = instrs(printed);
    let n = all.len();
    if n < 30 || !all[13].starts_with("Adr 29 ") || all[n - 1] != "Ret" {
        return Err("direct: unexpected caller frame".into());
    }
    let mov0 = nums(&all[n - 15], "Mov").ok_or("direct: no result move")?;
    if mov0.len() != 2 || mov0[0] != 0 {
        return Err("direct: no result move".into());
    }
    let instrs: Vec<String> = all[14..n - 15].to_vec();
    let mut calls = vec![];
    let mut i = 0;
    while i < instrs.len() {
        if instrs[i] == "Mov 19 0" && i + 31 <= instrs.len() && instrs[i + 18] == "Blr 29" {
            let mut a = vec![];
            for j in 0..8 {
                let m = nums(&instrs[i + 10 + j], "Mov").ok_or("direct: a call block")?;
                if m.len() != 2 || m[0] != j as u128 || m[1] < 19 {
                    return Err("direct: a call block".into());
                }
                a.push((m[1] - 19) as usize);
            }
            let last = nums(&instrs[i + 30], "Mov").ok_or("direct: a call block")?;
            if last.len() != 2 || last[1] != 10 {
                return Err("direct: a call block".into());
            }
            calls.push(Call { at: 56 + 4 * i, a, d: last[0] as usize });
            i += 31;
        } else {
            i += 1;
        }
    }
    let end = 56 + 4 * instrs.len();
    let mut rets = vec![];
    let mut heads = vec![];
    let mut jumps = vec![];
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(v) = nums(ins, "Branch") {
            let at = 56 + 4 * i;
            if v[0] < 1 << 63 && at + v[0] as usize == end {
                rets.push(at);
            }
            if v[0] >= 1 << 63 {
                let back = ((1u128 << 64) - v[0]) as usize;
                let head = at.checked_sub(back).filter(|h| *h >= 56).ok_or("direct: a jump before the code")?;
                jumps.push((head, at));
                if !heads.contains(&head) {
                    heads.push(head);
                }
            }
        }
    }
    heads.sort();
    let tails = heads.iter().map(|h| jumps.iter().filter(|j| j.0 == *h).map(|j| j.1).max().unwrap_or(*h)).collect();
    Ok(Body { instrs, calls, rets, heads, tails, v: mov0[1] as usize, base: 56 })
}

fn succs(b: &Body, at: usize) -> Res<Vec<usize>> {
    let i = (at - b.base) / 4;
    let ins = &b.instrs[i];
    let next = at + 4;
    let jump = |off: u128| -> Res<usize> {
        if off >= 1 << 63 {
            return at.checked_sub(((1u128 << 64) - off) as usize).ok_or_else(|| "direct: a jump before the code".to_string());
        }
        Ok(at + off as usize)
    };
    if let Some(v) = nums(ins, "Branch") {
        return Ok(vec![jump(v[0])?]);
    }
    for head in ["Cbz", "Bne", "Blo"] {
        if let Some(v) = nums(ins, head) {
            return Ok(vec![next, jump(*v.last().unwrap())?]);
        }
    }
    Ok(vec![next])
}

fn reach(b: &Body, from: usize, targets: &[usize], end: usize) -> Res<Vec<usize>> {
    let mut seen = vec![];
    let mut found = vec![];
    let mut todo = vec![from];
    let mut first = true;
    while let Some(at) = todo.pop() {
        if !first && (targets.contains(&at) || at == end) {
            if !found.contains(&at) {
                found.push(at);
            }
            continue;
        }
        first = false;
        if seen.contains(&at) || at > end {
            continue;
        }
        seen.push(at);
        todo.extend(succs(b, at)?);
    }
    found.sort();
    Ok(found)
}

const MAIN: &str = r#"define @NAME@_inner = @BODY@;

theorem @NAME@_shape: @NAME@_code = @CODE@
proof
  unfold [@NAME@_code_def, dfunc_def, @NAME@_inner_def]
  simp [frame_regs_def]
qed

theorem @NAME@_inner_size: size @NAME@_inner = @SIZE@
proof simp [@NAME@_inner_def, size_def] qed

theorem @NAME@_bytes: blen @NAME@_machine = @NAME@_size
proof simp [@NAME@_machine_def, @NAME@_size_def] qed

theorem @NAME@_contract: !f q n. (!p. tame (f p)) /\ installed @NAME@_code f q /\ q + @NAME@_size < WORD /\
  meets f (q + @NAME@_size) n @M@ @Z@ ==> meets f q (n + 96) @NAME@_writes @NAME@_spec
proof
  intro
  have ic "installed @CODE@ f q" { have x "installed @NAME@_code f q" { assumption }; unfold_at x [@NAME@_shape]; assumption }
  have sz "@NAME@_size = size @CODE@" { unfold [@NAME@_size_def, dfunc_size, @NAME@_inner_size]; simp }
  have mz "meets f (q + size @CODE@) n @M@ @Z@" { have m "meets f (q + @NAME@_size) n @M@ @Z@" { assumption }; unfold_at m [sz]; assumption }
  unfold [@NAME@_writes_def]
  apply func_direct "f" "q" "n" "n + 96" "@NAME@_inner" "@PERMS@" "@V@" "@NAME@_spec"
  { simp }
  { assumption }
  { assumption }
  { have a "q + @NAME@_size < WORD" { assumption }; unfold_at a [sz]; assumption }
  { intro1; intro1; intro1; intro1; intro1; intro
    have sp "@NAME@_spec U V r h Q" { assumption }
    unfold_at sp [@NAME@_spec_def]
@OWNED@ }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
    have hs "@NAME@_spec (safe R r (n + 96)) (safe W r (n + 96)) r h Q" { assumption }
    unfold_at hs [@NAME@_spec_def, @NAME@_call_def, contract_def, contract2_def, @NAME@_requires_def, reads_def, safe_def]
    have ins "installed @NAME@_inner f (q + 4 + 48 + 4)" { assumption }
    unfold_at ins [@NAME@_inner_def, installed_def, add_assoc]
    have bnd "q + @END@ < WORD" { have b "q + 4 + 48 + 4 + size @NAME@_inner < WORD" { assumption }; unfold_at b [@NAME@_inner_size]; arith }
    have fk "fine @K0@ @H0@" { assumption }
    have sk "stack R W @K0@ n" { assumption }
    have ox "!x. x < sp \/ sp + 96 <= x ==> @H0@ x = h x" { assumption }
    have cq "@CQ@" { assumption }
@SLICES@    obtain "?u. reaches f R W (Mach @K0@ z c (q + 4 + 48 + 4) @H0@) u /\ at u @G@"
      { have pc0 "q + 4 + 48 + 4 = q + 56" { arith }
        rewrite [pc0]
@REST@ }
    obtain "?k z1 c1 p1 h1. reaches f R W (Mach @K0@ z c (q + 4 + 48 + 4) @H0@) (Mach k z1 c1 p1 h1) /\ @GB@"
      { apply at_reach "f" "R" "W" "Mach @K0@ z c (q + 4 + 48 + 4) @H0@" "u" >> assumption }
    have pe "p1 = q + @END@" { assumption }
    have ep3 "q + 4 + 48 + 4 + @SIZE@ = p1" { rewrite [pe]; arith }
    exists "k" "z1" "c1" "h1"; conjs >> { { rewrite [@NAME@_inner_size, ep3]; assumption } | assumption } }
qed
"#;

const OWNED: &str = r#"    obtain "?i. i < lens r @U@ /\ q' = r @U@ + i" { apply owned_only "@PERMS@" "lens r" "r" "q'" "@U@" >> { assumption | { apply only_add; apply only_one } | apply only_one } }
    have li "i < lens r @U@" { assumption }
    unfold_at li [lens_def]
    have e "q' = r @U@ + i" { assumption }
    have vv "!i. i < r @U1@ ==> (V:num -> bool) (r @U@ + i)" { assumption }
    rewrite [e]; apply vv; assumption"#;

const SLICE: &str = r#"    have mm@B@ "!i. i < r @L@ ==> ((R:num -> bool) (r @B@ + i) /\ ~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)) /\ h (r @B@ + i) = @X@ i" { assumption }
    have lens@B@ "lens r @B@ = r @L@" { simp [lens_def] }
    have rr@B@ "!i. i < r @L@ ==> (R:num -> bool) (r @B@ + i)" { intro; use mm@B@ "i"; assumption }
    have ok@B@ "!i. i < r @L@ ==> ~(sp <= r @B@ + i + n /\ r @B@ + i < sp)"
      { intro1; intro; intro
        use mm@B@ "i"
        have no "~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }
        have yes "r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31" { split >> arith }
        absurd }
    have rin@B@ "!i. i < r @L@ ==> @H0@ (r @B@ + i) = @X@ i"
      { intro
        use mm@B@ "i"
        have no "~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }
        have e1 "@H0@ (r @B@ + i) = h (r @B@ + i)"
          { apply ox; cases "r @B@ + i < sp" { left; assumption } { right; cases "sp + 96 <= r @B@ + i" { assumption } { have yes "r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31" { split >> arith }; absurd } } }
        rewrite [e1]; assumption }
"#;

const WW: &str = r#"    have ww@B@ "!i. i < r @L@ ==> (W:num -> bool) (r @B@ + i)" { intro; have m "!i. i < r @L@ ==> (W:num -> bool) (r @B@ + i) /\ ~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }; use m "i"; assumption }
"#;

const CALL: &str = r#"at_state {
      words [@ADEFS@]
@HAVES@      apply call_through "f" "R" "W" "n" "@M@" "@Z@" "@A@" "@D@" "$R" "$Z" "$C" "$P" "$H" "@QF@" "$G"
      { simp [call_code_def, save_regs_def, arg_regs_def, back_regs_def, UPDATE_def]; unfold [installed_def, add_assoc]; conjs >> assumption }
      { arith }
      { arith }
      { assumption }
      { repeat { assumption | apply fine_update | arith | { unfold [WORD_def]; arith } | { focus [kw]; meson } } }
      { apply stack_same "@BASE@" >> { assumption | simp [update_at, update_same@PREV@] } }
      { have e "$R 29 = q + size @CODE@" { simp [update_at, update_same@PREV@] }; rewrite [e]; assumption }
      { intro; unfold [UPDATE_def]; auto }
      { label "@WHERE@" { intro_as "gz@N@"; intro
          have gj "!j. j < 8 ==> gz@N@ j = $R (@A@ j)" { assumption }
@TFACTS@@PICKS@          @SPECUNFOLD@
          repeat { simp [update_at, update_same] }
          exists @WIT@
          simp [t0, t1, t2, t3, t4, t5, t6, t7, update_at, update_same]
          conjs >> { assumption | { intro; conjs >> { @SLICEALTS@ | assumption | simp [] } } | { intro; assumption } | { intro; exists "w"; split >> { assumption | { intro; simp [] } | { intro; assumption } } } | arith | { unfold [WORD_def]; arith } | { { focus []; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@ADEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } } } } }
      { intro_as "k@N@" "z@N@" "c@N@" "h@N@" "g@N@"; intro
          have kr@N@ "!y. y < 10 /\ ~(y = @D@) ==> k@N@ y = $R y" { assumption }
          have kw@N@ "!y. k@N@ y < WORD" { have fk@N@ "fine k@N@ h@N@" { assumption }; unfold_at fk@N@ [fine_def]; intro; meson }
@KFACTS@          have k29_@N@ "k@N@ 29 = $R 29" { assumption }
          simp_keep k29_@N@ [update_at, update_same@PREV@]
          have k31_@N@ "k@N@ 31 = $R 31" { assumption }
          simp_keep k31_@N@ [update_at, update_same@PREV@]
          have gj@N@ "!j. j < 8 ==> g@N@ j = $R (@A@ j)" { assumption }
@CFACTS@          have mo@N@ "moves_on n (@M@ g@N@) $R $H k@N@ h@N@" { assumption }
          unfold_at mo@N@ [moves_on_def]
          have hm@N@ "!x. ~($R 31 <= x + n /\ x < $R 31) /\ ~@M@ g@N@ x ==> h@N@ x = $H x" { assumption }
          simp_keep hm@N@ [update_at, update_same@PREV@]
          have kout@N@ "!y. outer y ==> k@N@ y = $R y" { assumption }
          have kb@N@ "!y. outer y ==> k@N@ y = @K0@ y" { apply outer_trans "$R" >> { { apply kout@N@ } | repeat { assumption | apply outer_refl | apply outer_upd | simp [outer_def] } } }
          have qe@N@ "@ENSG@" { assumption | { conjs >> assumption } }
          simp_keep qe@N@ [@CLIST@]
@HW@          have mem@N@ "!x. ~(sp <= x + n /\ x < sp)@OUT@ ==> h@N@ x = $H x"
            { intro1; intro
              apply hm@N@ { assumption }
              { intro
                have p0 "@M@ g@N@ x" { assumption }
@PICKM@@WRITES@ } }
          have memo@N@ "!x. ~(sp <= x + n /\ x < sp) /\ ~owned @PERMS@ (lens r) r x ==> h@N@ x = @H0@ x"
            { intro1; intro
@MEMOBODY@ }
@RINS@          have pc@N@ "q + @AT@ + 124 = q + @NEXT@" { arith }
          rewrite [pc@N@]
@AFTER@ } }"#;

const EXIT: &str = r#"at_pc "q + @END@"; apply reach_here; @LEFT@unfold [at_def]; words [@ADEFS@]
            conjs >> { simp | { apply cq@W@ >> { { unfold [@NAME@_ensures_def]; conjs >> { assumption | arith | { focus [ap, as]; intro; meson } | { { focus []; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@ADEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } | { focus [ap, as, iv, rin]; auto 300 [@ADEFS@, @NAME@_ensures_def] } } } } | assumption | { intro; simp [] } } } | { simp [update_at, update_same]; apply cq@W@ >> { { unfold [@NAME@_ensures_def]; conjs >> { assumption | arith | { focus [ap, as]; intro; meson } | { { focus []; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as]; auto 300 [@ADEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } | { focus [ap, as, iv, rin]; auto 300 [@ADEFS@, @NAME@_ensures_def] } } } } | assumption | { intro; simp [] } } } | { apply outer_trans "@BASE@" >> { assumption | repeat { assumption | apply outer_refl | apply outer_upd | simp [outer_def] } } } | { intro; apply @MEMO@ >> assumption } | { intro; simp [] } }"#;

pub(crate) struct Leaf {
    pub ens: String,
    pub backs: Vec<String>,
    pub frame: String,
    pub written: String,
    pub actual: String,
}

struct Ctx<'a> {
    name: String,
    body: &'a Body,
    sites: &'a [CallSite],
    callees: Vec<(&'a FnDef, Signature)>,
    m: String,
    z: String,
    k0: String,
    h0: String,
    code: String,
    perms: String,
    end: usize,
    slots: Vec<(usize, bool, String)>,
    unique: Option<usize>,
    defs: String,
    adefs: String,
    params: Vec<(String, Place)>,
    call_asserts: Vec<Vec<String>>,
    post_asserts: Vec<Vec<String>>,
    ret_asserts: Vec<(Option<usize>, Vec<String>, Vec<String>)>,
    leaf: Option<Leaf>,
    stops: Vec<Option<usize>>,
    fin: String,
    marks: Vec<(usize, String, u32)>,
    lines: Vec<u32>,
    call_lines: Vec<u32>,
    loops: Vec<(String, String, Option<(usize, String)>)>,
    counter: std::cell::Cell<usize>,
}

#[derive(Clone)]
struct Path {
    last: Option<usize>,
    base: String,
    prev: String,
    vals: Vec<String>,
    rins: Vec<String>,
    memo: Option<String>,
    heap: String,
    goal: String,
    inside: Vec<(usize, String)>,
    through: Vec<usize>,
    roles: Vec<(usize, String)>,
    asserted: Option<usize>,
}

impl Ctx<'_> {
    fn targets(&self) -> Vec<usize> {
        let marks = self.marks.iter().map(|m| m.0);
        self.body.calls.iter().map(|c| c.at).chain(self.body.rets.iter().copied()).chain(self.body.heads.iter().copied()).chain(marks).collect()
    }

    fn stop(&self, t: usize, path: &Path) -> Res<String> {
        if self.marks.iter().any(|m| m.0 == t) && path.asserted != Some(t) {
            return self.after(t, path, "");
        }
        if let Some(ci) = self.body.calls.iter().position(|c| c.at == t) {
            return self.call(ci, path);
        }
        if let Some(l) = self.body.heads.iter().position(|h| *h == t) {
            return match path.inside.iter().position(|(i, _)| *i == l) {
                Some(level) => match self.stops.get(l).copied().flatten() {
                    Some(stop) if !path.through.contains(&l) => {
                        let mut on = path.clone();
                        on.through.push(l);
                        on.asserted = Some(t);
                        Ok(format!(
                            "{{ {{ {} }} | {{ at_state {{ have bk \"$R {stop} = 1\" {{ simp [update_at, update_same{}] }}\n{} }} }} }}",
                            self.back(l, level, path),
                            path.prev,
                            self.after(t, &on, "            ")?
                        ))
                    }
                    _ => Ok(self.back(l, level, path)),
                },
                None => self.enter(l, path),
            };
        }
        Ok(match self.body.rets.iter().position(|r| *r == t) {
            Some(ri) => self.exit(path, self.ret_list(ri), Some(t)),
            None => self.exit(path, self.ret_list(self.ret_asserts.len().saturating_sub(1)), None),
        })
    }

    fn claim(&self, l: usize) -> Vec<String> {
        if let Some(leaf) = &self.leaf {
            let mut out: Vec<String> = self.param_regs().iter().map(|y| format!("@K@ {y} = r {y}")).collect();
            out.push("(!y. 16 <= y ==> @K@ y = r y)".into());
            out.push(leaf.frame.clone());
            for y in self.frozen(l) {
                out.push(format!("@K@ {y} = fz{l}_{y}"));
            }
            let own = self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@");
            out.push(match &self.loops[l].2 {
                Some((d, ens)) => format!("(({own}) \\/ (@K@ {d} = 1 /\\ {ens}))"),
                None => format!("({own})"),
            });
            return out;
        }
        let mut out = vec![
            "fine @K@ @H@".to_string(),
            "stack R W @K@ n".to_string(),
            format!("@K@ 29 = q + size {}", self.code),
            "@K@ 31 = sp".to_string(),
            format!("(!y. outer y ==> @K@ y = {} y)", self.k0),
            format!("(!x. ~(sp <= x + n /\\ x < sp) /\\ ~owned {} (lens r) r x ==> @H@ x = {} x)", self.perms, self.h0),
        ];
        for y in self.param_regs() {
            out.push(format!("@K@ {y} = r {y}"));
        }
        for (b, uniq, x) in &self.slots {
            if !uniq {
                out.push(format!("(!i. i < r {} ==> @H@ (r {b} + i) = {x} i)", b + 1));
            }
        }
        for y in self.frozen(l) {
            out.push(format!("@K@ {y} = fz{l}_{y}"));
        }
        let own = self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@");
        out.push(match &self.loops[l].2 {
            Some((d, ens)) => format!("(({own}) \\/ (@K@ {d} = 1 /\\ {ens}))"),
            None => format!("({own})"),
        });
        out
    }

    fn written(&self, from: usize, to: usize) -> Vec<usize> {
        let mut out = vec![];
        for (i, ins) in self.body.instrs.iter().enumerate() {
            let at = self.body.base + 4 * i;
            if at < from || at > to {
                continue;
            }
            if let Some(c) = self.body.calls.iter().find(|c| c.at <= at && at < c.at + 124) {
                out.push(c.d);
                continue;
            }
            let mut words = ins.split_whitespace();
            let op = words.next().unwrap_or("");
            if ["Cmp", "Cbz", "Bne", "Blo", "Branch", "Strx", "Strb", "Blr", "Ret", "Subsp", "Addsp"].contains(&op) {
                continue;
            }
            if let Some(d) = words.next().and_then(|w| w.parse::<usize>().ok()) {
                out.push(d);
            }
        }
        out
    }

    fn frozen(&self, l: usize) -> Vec<usize> {
        let (head, tail) = (self.body.heads[l], self.body.tails[l]);
        let nested = (0..self.body.heads.len()).any(|o| o != l && self.body.heads[o] < head && tail < self.body.tails[o]);
        if !nested {
            return vec![];
        }
        let inside = self.written(head, tail);
        let all = self.written(0, usize::MAX);
        let params = self.param_regs();
        (0..10).filter(|y| all.contains(y) && !inside.contains(y) && !params.contains(y)).collect()
    }

    fn param_regs(&self) -> Vec<usize> {
        let mut out = vec![];
        for (_, place) in &self.params {
            match place {
                Place::Slice(n, _) | Place::Unique(n, _) => out.extend([*n, n + 1]),
                Place::Param(n) => out.push(*n),
                _ => {}
            }
        }
        out
    }

    fn inside_path(&self) -> Path {
        Path {
            last: None,
            base: "@K@".into(),
            prev: String::new(),
            vals: self.slots.iter().map(|(b, uniq, x)| if *uniq { format!("(\\i. @H@ (r {b} + i))") } else { x.clone() }).collect(),
            rins: vec![],
            memo: None,
            heap: "@H@".into(),
            goal: String::new(),
            inside: vec![],
            through: vec![],
            roles: vec![],
            asserted: None,
        }
    }

    fn at(text: &str, k: &str, h: &str) -> String {
        text.replace("@K@", k).replace("@H@", h)
    }

    fn inv(&self, l: usize) -> String {
        let parts: Vec<String> = self.claim(l).iter().map(|c| Self::at(c, "k", "h1")).collect();
        format!("(\\k z1 c1 p1 h1. p1 = q + {} /\\ {})", self.body.heads[l], parts.join(" /\\ "))
    }

    fn measure(&self, l: usize, k: &str) -> String {
        let m = Self::at(&self.translate_at(&self.loops[l].1, &self.inside_path(), "@K@"), k, "h1");
        match &self.loops[l].2 {
            Some((d, _)) => format!("(if {k} {d} = 1 then 0 else ({m}) + 1)"),
            None => m,
        }
    }

    fn holds(&self, l: usize, path: &Path, tag: usize) -> String {
        let claim = self.claim(l);
        let prev = &path.prev;
        let i = "            ";
        let mut out = String::new();
        let st = |j: usize| Self::at(&claim[j], "$R", "$H");
        out += &format!("{i}have e{tag}_0 \"{}\" {{ repeat {{ assumption | apply fine_update | arith | {{ unfold [WORD_def]; arith }} | {{ focus [kw]; meson }} | {{ focus [kw, iv]; auto 300 [] }} }} }}\n", st(0));
        out += &format!("{i}have e{tag}_1 \"{}\" {{ {{ assumption }} | {{ apply stack_same \"{}\" >> {{ assumption | simp [update_at, update_same{prev}] }} }} }}\n", st(1), path.base);
        out += &format!("{i}have e{tag}_2 \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(2));
        out += &format!("{i}have e{tag}_3 \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(3));
        out += &format!(
            "{i}have e{tag}_4 \"{}\" {{ {{ assumption }} | {{ apply outer_trans \"{}\" >> {{ assumption | repeat {{ assumption | apply outer_refl | apply outer_upd | simp [outer_def] }} }} }} }}\n",
            st(4).trim_start_matches('(').trim_end_matches(')'),
            path.base
        );
        out += &format!(
            "{i}have e{tag}_5 \"{}\" {{ {{ assumption }} | {{ intro; apply {} >> assumption }} | {{ intro; simp [] }} }}\n",
            st(5).strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(""),
            path.memo.clone().unwrap_or_else(|| "memo_none".into())
        );
        let mut j = 6;
        for _ in self.param_regs() {
            out += &format!("{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(j));
            j += 1;
        }
        for (idx, (_, uniq, _)) in self.slots.iter().enumerate() {
            if !uniq {
                out += &format!(
                    "{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ intro; apply {}; assumption }} }}\n",
                    st(j).strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(""),
                    path.rins[idx]
                );
                j += 1;
            }
        }
        for _ in self.frozen(l) {
            out += &format!("{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(j));
            j += 1;
        }
        out
    }

    fn logic(&self, path: &Path) -> String {
        let base = format!(
            "arith | {{ diffs; arith }} | {{ apply diff_down; arith }} | {{ focus [ap, as, iv]; intro; meson }} | {{ focus [ap, as, iv]; paths 300 [{a}] }} | {{ focus [ap, as, iv, rin]; paths 300 [{a}] }}",
            a = self.adefs
        );
        let returned = match self.loops.iter().any(|l| l.2.is_some()) {
            true => format!(
                "{{ apply done_lt0; {{ arith | {{ focus [ap, as, iv]; paths 300 [{a}] }} }} }} | \
                 {{ apply done_lt1 >> {{ arith | {{ diffs; arith }} | {{ apply diff_down; arith }} | {{ focus [ap, as, iv]; paths 300 [{a}] }} }} }} | \
                 {{ left; conjs >> {{ assumption | {base} }} }} | \
                 {{ right; conjs >> {{ assumption | arith | {{ focus [ap, as, iv, rin]; paths 300 [{a}, {n}_ensures_def] }} }} }} | \
                 {{ conjs >> {{ assumption | {base} | {{ focus [ap, as, iv, rin]; paths 300 [{a}, {n}_ensures_def] }} }} }} | ",
                a = self.adefs,
                n = self.name
            ),
            false => String::new(),
        };
        format!("{{ repeat {{ simp [regs_def, update_at, update_same{}] }}; {{ {returned}{base} }} }}", path.prev)
    }

    fn focused(text: &str, path: &Path) -> String {
        let roles: String = path.roles.iter().map(|(_, r)| format!("{r}, ")).collect();
        text.replace("focus [pre, inv, rd]", &format!("focus [pre, {roles}rd]")).replace("focus [inv, cd]", &format!("focus [{roles}cd]"))
    }

    fn top(&self, l: usize) -> bool {
        let (head, tail) = (self.body.heads[l], self.body.tails[l]);
        !(0..self.body.heads.len()).any(|o| o != l && self.body.heads[o] < head && tail < self.body.tails[o])
    }

    fn enter_leaf(&self, l: usize, path: &Path, leaf: &Leaf, mode: u8) -> Res<String> {
        let back = Self::focused(&leaf.backs[l], path);
        let ens = Self::focused(&leaf.ens, path);
        let arrive = format!(
            "label \"line {}: the loop invariant on entry\" {{ {{ simp [at_def, UPDATE_def]; {ens} }} | \
             {{ simp [at_def, regs_def, update_same]; {{ {{ diffs; conjs >> {{ {back} }} }} | {{ conjs >> {{ {back} }} }} }} }} }}",
            self.line(l)
        );
        if mode == 2 {
            let c = self.counter.get() + 1;
            self.counter.set(c);
            let left = "left; ".repeat(path.inside.len());
            return Ok(format!(
                "at_state {{\n            words [{a}]\n            \
                 obtain \"?w. reaches f R W (Mach $R $Z $C $P $H) w /\\ at w {fin}\" {{ apply lt{l}\n            {arrive} }}\n            \
                 have gw{c} \"at w {fin}\" {{ assumption }}\n            \
                 exists \"w\"; split {{ assumption }} {{ {{ {left}assumption }} | {{ {left}simp_at gw{c} []; assumption }} }} }}",
                a = self.adefs,
                fin = self.fin
            ));
        }
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let name = match mode {
            1 => format!("lt{l}"),
            _ => format!("lo{n}"),
        };
        let head = self.body.heads[l];
        let inv = self.inv(l);
        let mu = self.measure(l, "(regs u)");
        let mk = self.measure(l, &format!("k{n}"));
        let step = format!("(($G) u) \\/ at u {inv} /\\ (\\u. {mu}) u < {mk}");
        let (k, h) = (format!("k{n}"), format!("h{n}"));
        let mut names = String::new();
        let mut prev = String::new();
        for y in self.param_regs() {
            names += &format!("          have k{y}_{n} \"{k} {y} = r {y}\" {{ assumption }}\n");
            prev += &format!(", k{y}_{n}");
        }
        let mut inner = path.clone();
        inner.base = k.clone();
        inner.prev = prev;
        inner.heap = h.clone();
        inner.goal = step;
        inner.inside.push((l, mk.clone()));
        inner.asserted = Some(head);
        let tail = self.body.tails[l];
        inner.roles.retain(|(o, _)| self.body.heads[*o] < head && tail <= self.body.tails[*o]);
        inner.roles.push((l, format!("inv{n}x")));
        for (idx, (b, uniq, x)) in self.slots.iter().enumerate() {
            let m = b + 1;
            if *uniq {
                inner.vals[idx] = format!("(\\i. {h} (r {b} + i))");
                continue;
            }
            let name = format!("rd{b}_{n}");
            names += &match self.unique {
                Some(u) => format!(
                    "          have {name} \"!i. i < r {m} ==> {h} (r {b} + i) = {x} i\"\n            \
                     {{ apply frame_read \"{h}\" \"h\" \"r {u}\" \"r {}\" \"r {b}\" \"r {m}\" \"{x}\" >> {{ assumption | {{ intro; auto }} | auto }} }}\n",
                    u + 1
                ),
                None => format!("          have {name} \"!i. i < r {m} ==> {h} (r {b} + i) = {x} i\" {{ intro; auto }}\n"),
            };
            inner.vals[idx] = x.clone();
            inner.rins[idx] = name;
        }
        let body = match &self.loops[l].2 {
            Some((d, ens)) => {
                let own = Self::at(&self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@"), &k, &h);
                let ens = Self::at(ens, &k, &h);
                let first = self.after(head, &inner, "            ")?;
                let second = self.after(head, &inner, "            ")?;
                let at = self.claim(l).len();
                format!(
                    "          cases inv{n}x_{at}\n          \
                     {{ have oo{n} \"{own}\" {{ conjs >> assumption }}\n            split_role oo{n} inv{n}xo\n{first} }}\n          \
                     {{ have rr{n} \"{k} {d} = 1 /\\ {ens}\" {{ conjs >> assumption }}\n            simp_at rr{n} []\n{second} }}"
                )
            }
            None => self.after(head, &inner, "          ")?,
        };
        let mut freeze = String::new();
        for y in self.frozen(l) {
            freeze += &format!(
                "obtain \"?fz{l}_{y}. fz{l}_{y} = $R {y}\" {{ exists \"$R {y}\"; simp [] }}\n            \
                 have fd{y}_{n} \"fz{l}_{y} = $R {y}\" {{ assumption }}\n            \
                 simp_keep fd{y}_{n} [update_at, update_same{}]\n            ",
                path.prev
            );
        }
        let theorem = format!(
            "have {name} \"!t. at t {inv} ==> ?u. reaches f R W t u /\\ (($G) u)\"\n            \
             {{ apply mloop \"f\" \"R\" \"W\" \"\\u. at u {inv}\" \"\\u. {mu}\" \"$G\"\n          \
             apply at_all\n          intro_as \"k{n}\" \"zz{n}\" \"cc{n}\" \"pp{n}\" \"h{n}\"\n          intro_role inv{n}x\n          \
             rewrite [inv{n}x_0]\n          repeat {{ unfold [regs_def] }}\n          forget_since mk0\n{names}{body} }}\n"
        );
        if mode == 1 {
            return Ok(theorem);
        }
        Ok(format!(
            "at_state {{\n            words [{a}]\n            {freeze}{theorem}            apply {name}\n            {arrive} }}",
            a = self.adefs
        ))
    }

    fn enter(&self, l: usize, path: &Path) -> Res<String> {
        if let Some(leaf) = &self.leaf {
            return self.enter_leaf(l, path, leaf, if self.top(l) { 2 } else { 0 });
        }
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let head = self.body.heads[l];
        let inv = self.inv(l);
        let mu = self.measure(l, "(regs u)");
        let mk = self.measure(l, &format!("k{n}"));
        let step = format!("({}) \\/ at u {inv} /\\ (\\u. {mu}) u < {mk}", path.goal);
        let (k, h) = (format!("k{n}"), format!("h{n}"));
        let mut names = String::new();
        let mut prev = String::new();
        let mut j = 7;
        names += &format!("          have k29_{n} \"{k} 29 = q + size {}\" {{ assumption }}\n", self.code);
        names += &format!("          have k31_{n} \"{k} 31 = sp\" {{ assumption }}\n");
        names += &format!("          have kw{n} \"!y. {k} y < WORD\" {{ have fk{n} \"fine {k} {h}\" {{ assumption }}; unfold_at fk{n} [fine_def]; intro; meson }}\n");
        names += &format!(
            "          have memo{n} \"!x. ~(sp <= x + n /\\ x < sp) /\\ ~owned {} (lens r) r x ==> {h} x = {} x\" {{ assumption }}\n",
            self.perms, self.h0
        );
        for y in self.param_regs() {
            names += &format!("          have k{y}_{n} \"{k} {y} = r {y}\" {{ assumption }}\n");
            prev += &format!(", k{y}_{n}");
            j += 1;
        }
        prev += &format!(", k29_{n}, k31_{n}");
        let mut inner = path.clone();
        inner.base = k.clone();
        inner.prev = prev;
        inner.memo = Some(format!("memo{n}"));
        inner.heap = h.clone();
        inner.goal = step.clone();
        inner.inside.push((l, mk.clone()));
        inner.asserted = Some(head);
        for (idx, (b, uniq, x)) in self.slots.iter().enumerate() {
            let name = format!("rin{b}_{n}");
            match uniq {
                true => {
                    let v = format!("(\\i. {h} (r {b} + i))");
                    names += &format!("          have {name} \"!i. i < r {} ==> {h} (r {b} + i) = {v} i\" {{ intro; simp [] }}\n", b + 1);
                    inner.vals[idx] = v;
                }
                false => {
                    names += &format!("          have {name} \"!i. i < r {} ==> {h} (r {b} + i) = {x} i\" {{ assumption }}\n", b + 1);
                    inner.vals[idx] = x.clone();
                    j += 1;
                }
            }
            inner.rins[idx] = name;
        }
        let _ = j;
        let body = self.after(head, &inner, "          ")?;
        let holds = self.holds(l, path, n);
        let mut freeze = String::new();
        for y in self.frozen(l) {
            freeze += &format!(
                "obtain \"?fz{l}_{y}. fz{l}_{y} = $R {y}\" {{ exists \"$R {y}\"; simp [] }}\n            \
                 have fd{y}_{n} \"fz{l}_{y} = $R {y}\" {{ assumption }}\n            \
                 simp_keep fd{y}_{n} [update_at, update_same{}]\n            ",
                path.prev
            );
        }
        Ok(format!(
            "at_state {{\n            words [{a}]\n            {freeze}\
             have lo{n} \"!t. at t {inv} ==> ?u. reaches f R W t u /\\ ({goal})\"\n            \
             {{ apply mloop \"f\" \"R\" \"W\" \"\\u. at u {inv}\" \"\\u. {mu}\" \"\\u. {goal}\"\n          \
             apply at_all\n          intro_as \"k{n}\" \"zz{n}\" \"cc{n}\" \"pp{n}\" \"h{n}\"\n          intro_role iv{n}\n          \
             rewrite [iv{n}_0]\n          repeat {{ unfold [regs_def] }}\n{names}{body} }}\n\
             {holds}            apply lo{n}; unfold [at_def]\n            \
             conjs >> {{ assumption | simp | {logic} }} }}",
            a = self.adefs,
            goal = path.goal,
            logic = self.logic(path)
        ))
    }

    fn line(&self, l: usize) -> u32 {
        self.lines.get(l).copied().unwrap_or(0)
    }

    fn back(&self, l: usize, level: usize, path: &Path) -> String {
        format!("label \"line {}: the loop invariant after the body, or the measure\" {{ {} }}", self.line(l), self.back_at(l, level, path))
    }

    fn back_at(&self, l: usize, level: usize, path: &Path) -> String {
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let nav = format!("{}right; ", "left; ".repeat(path.inside.len() - 1 - level));
        if let Some(leaf) = &self.leaf {
            let back = Self::focused(&leaf.backs[l], path);
            return format!(
                "at_state {{\n            words [{a}]\n            apply reach_here; {nav}simp [at_def, regs_def, update_same]\n            \
                 {{ {{ diffs; conjs >> {{ {back} }} }} | {{ conjs >> {{ {back} }} }} }} }}",
                a = self.adefs
            );
        }
        let holds = self.holds(l, path, n);
        format!(
            "at_state {{\n            words [{a}]\n{holds}            apply reach_here; {nav}unfold [at_def]\n            \
             conjs >> {{ assumption | simp | {logic} }} }}",
            a = self.adefs,
            logic = self.logic(path)
        )
    }

    fn ret_list(&self, i: usize) -> &[String] {
        self.ret_asserts.get(i).map(|r| r.2.as_slice()).unwrap_or(&[])
    }

    fn slot_index(&self, b: usize) -> Res<usize> {
        self.slots.iter().position(|(s, _, _)| *s == b).ok_or_else(|| "direct: a slice that is not a parameter".to_string())
    }

    fn after(&self, from: usize, path: &Path, indent: &str) -> Res<String> {
        if path.asserted != Some(from) && self.marks.iter().any(|m| m.0 == from) {
            let mut on = path.clone();
            on.asserted = Some(from);
            let mut now = path.clone();
            now.heap = "$H".into();
            let mut haves = String::new();
            for (_, p, line) in self.marks.iter().filter(|m| m.0 == from) {
                let c = self.counter.get() + 1;
                self.counter.set(c);
                if self.leaf.is_none() {
                    let text = self.haves(std::slice::from_ref(p), path, &format!("m{c}"), &format!("{indent}  "));
                    haves += &match text.split_once("\" { ") {
                        Some((a, b)) => match b.split_once(" }\n") {
                            Some((proof, rest)) => format!("{a}\" {{ label \"line {line}: this assert\" {{ {proof} }} }}\n{rest}"),
                            None => text.clone(),
                        },
                        None => text.clone(),
                    };
                    continue;
                }
                haves += &format!(
                    "{indent}  have asm{c} \"{}\" {{ label \"line {line}: this assert\" {{ repeat {{ simp [update_at, update_same{}] }}; {} }} }}\n{indent}  simp_keep asm{c} [update_at, update_same{}]\n",
                    self.translate(p, &now),
                    path.prev,
                    Self::focused(&format!("{{ {{ focus [pre, inv, rd]; auto 300 [{a}] }} | auto 300 [{a}] }}", a = self.adefs), path),
                    path.prev
                );
            }
            return Ok(format!("{indent}at_state {{\n{haves}{} }}", self.after(from, &on, &format!("{indent}  "))?));
        }
        if from == self.end {
            let last = self.ret_asserts.len().saturating_sub(1);
            return Ok(format!("{indent}{}", self.exit(path, self.ret_list(last), None)));
        }
        if let Some(ci) = self.body.calls.iter().position(|c| c.at == from) {
            return Ok(format!("{indent}{}", self.call(ci, path)?));
        }
        if self.body.heads.contains(&from) && path.inside.last().map(|(l, _)| self.body.heads[*l]) != Some(from) {
            return Ok(format!("{indent}{}", self.stop(from, path)?));
        }
        let targets = self.targets();
        let next = reach(self.body, from, &targets, self.end)?;
        if next.is_empty() {
            return Err("direct: a path that does not reach the end".into());
        }
        let mut alts = vec![];
        let mut moved = path.clone();
        moved.asserted = None;
        for t in &next {
            alts.push(format!("{{ at_pc \"q + {t}\"; {} }}", self.stop(*t, &moved)?));
        }
        let quoted: Vec<String> = next.iter().map(|t| format!("\"q + {t}\"")).collect();
        Ok(format!("{indent}run_to {} [{}] >> {{\n{indent}{} }}", quoted.join(" "), self.adefs, alts.join(&format!("\n{indent}| "))))
    }

    fn translate(&self, p: &str, path: &Path) -> String {
        self.translate_at(p, path, "$R")
    }

    fn translate_at(&self, p: &str, path: &Path, regs: &str) -> String {
        if self.leaf.is_some() {
            let mut t = ident_replace(&ident_replace(&crate::direct::reads(p), "h1", &path.heap), "s", regs);
            for (x, place) in &self.params {
                match place {
                    Place::Slice(n, _) | Place::Unique(n, _) => t = ident_replace(&t, &format!("len_{x}"), &format!("(r {})", n + 1)),
                    Place::Param(n) => t = ident_replace(&t, &format!("v_{x}"), &format!("(r {n})")),
                    _ => {}
                }
            }
            return t;
        }
        let mut t = ident_replace(p, "s", regs);
        for (x, place) in &self.params {
            match place {
                Place::Slice(n, _) | Place::Unique(n, _) => {
                    t = ident_replace(&t, &format!("len_{x}"), &format!("(r {})", n + 1));
                    if let Some(i) = self.slots.iter().position(|(b, _, _)| b == n) {
                        t = ident_replace(&t, &format!("v_{x}"), &path.vals[i]);
                    }
                }
                Place::Param(n) => t = ident_replace(&t, &format!("v_{x}"), &format!("(r {n})")),
                _ => {}
            }
        }
        t
    }

    fn haves(&self, list: &[String], path: &Path, tag: &str, indent: &str) -> String {
        list.iter()
            .enumerate()
            .map(|(i, p)| {
                let name = format!("as{tag}_{i}");
                format!(
                    "{indent}have {name} \"{}\" {{ repeat {{ simp [update_at, update_same{}] }}; {{ {{ focus [ap, as]; intro; meson }} | {{ focus [ap, as]; paths 300 [{a}] }} | {{ focus [ap, as, rin]; paths 300 [{a}] }} }} }}\n{indent}simp_keep {name} [update_at, update_same{}]\n",
                    self.translate(p, path),
                    path.prev,
                    path.prev,
                    a = self.adefs
                )
            })
            .collect()
    }

    fn exit(&self, path: &Path, list: &[String], point: Option<usize>) -> String {
        let w = match self.unique {
            Some(u) => format!(" \"{}\"", path.vals[self.slot_index(u).unwrap_or(0)]),
            None => String::new(),
        };
        let inner = fill(
            EXIT,
            &[
                ("END", self.end.to_string()),
                ("LEFT", "left; ".repeat(path.inside.len())),
                ("W", w),
                ("NAME", self.name.clone()),
                ("DEFS", self.defs.clone()),
                ("ADEFS", self.adefs.clone()),
                ("BASE", path.base.clone()),
                ("MEMO", path.memo.clone().unwrap_or_else(|| "memo_none".into())),
            ],
        );
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let haves = self.haves(list, path, &n.to_string(), "            ");
        let what = format!("the ensures of {} at a return", self.name.trim_start_matches("pel_"));
        if let Some(leaf) = &self.leaf {
            let rest = format!("simp [at_def, UPDATE_def]; {}", Self::focused(&leaf.ens, path));
            let left = "left; ".repeat(path.inside.len());
            let close = match left.is_empty() {
                true => rest,
                false => format!("{{ {{ {left}{rest} }} | {{ {rest} }} }}"),
            };
            return format!(
                "at_state {{\n            words [{a}]\n{haves}            run_to \"r 30\" [{a}] >> {{ at_pc \"r 30\"; label \"{what}\" {{ apply reach_here; {close} }} }} }}",
                a = self.adefs
            );
        }
        let finish = match point {
            Some(_) => format!("run_to \"q + {}\" [{}] >> {{ label \"{what}\" {{ {inner} }} }}", self.end, self.adefs),
            None => format!("label \"{what}\" {{ {inner} }}"),
        };
        format!("at_state {{\n            words [{}]\n{haves}            {finish} }}", self.adefs)
    }

    fn call(&self, ci: usize, path: &Path) -> Res<String> {
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let call = &self.body.calls[ci];
        let site = self.sites.get(ci).ok_or("direct: more calls in the code than in the source")?;
        let (cf, cg) = self
            .callees
            .iter()
            .find(|(f, _)| f.name == site.callee)
            .ok_or("direct: an unknown callee")?;
        let cname = format!("pel_{}", cf.name);
        let a = call.a.iter().enumerate().fold("(\\j. 0)".to_string(), |t, (j, v)| match v {
            0 => t,
            v => format!("(UPDATE {t} {j} {v})"),
        });
        let val_of = |from: usize| -> Res<String> { Ok(path.vals[self.slot_index(from)?].clone()) };
        let mut args_g = vec![];
        let mut args_gn = vec![];
        let mut wits = vec![];
        let mut si = 0;
        for (x, _) in &cf.params {
            match &cg.before[x] {
                Place::Slice(j, _) | Place::Unique(j, _) => {
                    let (_, from) = site.slices.get(si).copied().ok_or("direct: a slice argument")?;
                    si += 1;
                    let v = val_of(from)?;
                    args_g.push(format!("(g {}) {v}", j + 1));
                    args_gn.push(format!("(g{n} {}) {v}", j + 1));
                    wits.push(format!("\"{v}\""));
                }
                Place::Param(j) => {
                    args_g.push(format!("(g {j})"));
                    args_gn.push(format!("(g{n} {j})"));
                }
                _ => return Err("direct: a callee parameter".into()),
            }
        }
        let wn = format!("w{n}");
        let (qf, ensg, hw) = match site.unique {
            Some((j, _)) => (
                format!(
                    "\\g v h2. ?{wn}. {} /\\ (!i. i < g {} ==> h2 (g {j} + i) = {wn} i)",
                    post(cf, &format!("{} {wn}", args_g.join(" ")), "v")?,
                    j + 1
                ),
                post(cf, &format!("{} {wn}", args_gn.join(" ")), &format!("(k{n} {})", call.d))?,
                format!(
                    "          have hw{n} \"!i. i < g{n} {} ==> h{n} (g{n} {j} + i) = {wn} i\" {{ assumption }}\n          simp_keep hw{n} [c0_{n}, c1_{n}, c2_{n}, c3_{n}, c4_{n}, c5_{n}, c6_{n}]\n",
                    j + 1
                ),
            ),
            None => (
                format!("\\g v h2. {}", post(cf, &args_g.join(" "), "v")?),
                post(cf, &args_gn.join(" "), &format!("(k{n} {})", call.d))?,
                String::new(),
            ),
        };
        let mut picks = String::new();
        let k = site.k;
        for level in 0..k {
            let c = k - 1 - level;
            let cond = if level == 0 { "{ simp [t7, update_at, update_same] }" } else { "{ simp [update_at, update_same] }" };
            picks += &format!("          apply pick_at \"{c}\"\n          {cond}\n");
        }
        if site.n > 1 && k < site.n - 1 {
            let cond = if k == 0 { "{ simp [t7, update_at, update_same] }" } else { "{ simp [update_at, update_same] }" };
            picks += &format!("          apply pick_first\n          {cond}\n");
        }
        let writes: Vec<String> = self.sites_writes();
        let mut pickm = String::new();
        let mut cur = format!("g{n}");
        let mut last = "p0".to_string();
        if site.n > 1 {
            for level in 0..k {
                let c = k - 1 - level;
                let a_w = &writes[level];
                let rest = fold_pickm(&writes[level + 1..]);
                let next = format!("(UPDATE {cur} 7 {c})");
                let cond = if level == 0 { format!("{{ simp [c7_{n}] }}") } else { "{ simp [update_at] }".to_string() };
                pickm += &format!(
                    "                have p{} \"{rest} {next} x\" {{ apply pickm_skip \"{a_w}\" \"{rest}\" \"{cur}\" \"x\" \"{c}\" >> {{ {{ apply {last} }} | assumption | {cond} }} }}\n",
                    level + 1
                );
                last = format!("p{}", level + 1);
                cur = next;
            }
            if k < site.n - 1 {
                let rest = fold_pickm(&writes[k + 1..]);
                let cond = if k == 0 { format!("{{ simp [c7_{n}] }}") } else { "{ simp [update_at] }".to_string() };
                pickm += &format!(
                    "                have pw \"{} {cur} x\" {{ apply pickm_stop \"{}\" \"{rest}\" \"{cur}\" \"x\" >> {{ {{ apply {last} }} | assumption | {cond} }} }}\n",
                    writes[k], writes[k]
                );
                last = "pw".to_string();
            }
        }
        let clist: String = (0..8).map(|j| format!("c{j}_{n}")).collect::<Vec<_>>().join(", ");
        let (out, writes_proof, outproof) = match site.unique {
            None => (
                String::new(),
                format!(
                    "                have no \"~pel_{}_writes {cur} x\" {{ apply {cname}_reads_only }}\n                absurd",
                    cf.name
                ),
                String::new(),
            ),
            Some((j, from)) => (
                format!(" /\\ ~(r {from} <= x /\\ x < r {from} + r {})", from + 1),
                format!(
                    "                have wr \"pel_{cn}_writes {cur} x\" {{ apply {last} }}\n                unfold_at wr [pel_{cn}_writes_def]\n                \
                     have ow1 \"owned (UPDATE (\\y. Dead) {j} Unique) (lens {cur}) {cur} x\" {{ {drops}assumption }}\n                \
                     have rg \"{cur} {j} <= x /\\ x < {cur} {j} + {cur} ({j} + 1)\" {{ apply owned_one; assumption }}\n                \
                     simp_keep rg [update_at, update_same, {clist}]\n                absurd",
                    cn = cf.name,
                    drops = site.drops
                ),
                format!(
                    " | {{ intro; have ow \"owned {} (lens r) r x\" {{ apply owned_take \"{}\" \"lens r\" \"r\" \"{from}\" \"x\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{from}]; arith }} | arith }} }}; absurd }}",
                    self.perms, self.perms
                ),
            ),
        };
        let memobody = match &path.memo {
            None => format!("              apply mem{n} >> {{ assumption{outproof} }}"),
            Some(m) => format!(
                "              have a \"h{n} x = $H x\" {{ apply mem{n} >> {{ assumption{outproof} }} }}\n              rewrite [a]; apply {m} >> assumption"
            ),
        };
        let mut new = path.clone();
        new.last = Some(ci);
        new.base = format!("k{n}");
        let mut prev = String::new();
        for y in (0..10).filter(|y| *y != call.d) {
            prev += &format!(", k{y}_{n}");
        }
        prev += &format!(", k29_{n}, k31_{n}");
        new.prev = prev;
        new.memo = Some(format!("memo{n}"));
        new.heap = format!("h{n}");
        let mut rins = String::new();
        for (idx, (b, _, _)) in self.slots.iter().enumerate() {
            let l = b + 1;
            let name = format!("rin{b}_{n}");
            match site.unique {
                Some((_, from)) if from == *b => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {wn} i\" {{ assumption }}\n"
                    );
                    new.vals[idx] = wn.clone();
                }
                Some((_, from)) => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }} | {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"r {}\" >> assumption }} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                        path.vals[idx],
                        from + 1,
                        path.rins[idx]
                    );
                }
                None => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ apply ok{b}; assumption }} }}; rewrite [a]; apply {} ; assumption }}\n",
                        path.vals[idx],
                        path.rins[idx]
                    );
                }
            }
            new.rins[idx] = name;
        }
        let mut posts = String::new();
        for (i, p) in self.post_asserts.get(ci).map(|v| v.as_slice()).unwrap_or(&[]).iter().enumerate() {
            let name = format!("ap{n}_{i}");
            posts += &format!(
                "          have {name} \"{}\" {{ repeat {{ simp [{}] }}; {{ {{ focus []; paths 300 [{a}] }} | {{ focus [ap, as, rin]; paths 300 [{a}] }} }} }}\n          simp_keep {name} [{}]\n",
                self.translate_at(p, &new, &format!("k{n}")),
                new.prev.trim_start_matches(", "),
                new.prev.trim_start_matches(", "),
                a = self.adefs
            );
        }
        rins += &posts;
        let mut alts = vec![];
        for (b, uniq, _) in &self.slots {
            alts.push(format!("{{ apply rr{b}; assumption }}"));
            alts.push(format!("{{ apply ok{b}; assumption }}"));
            if *uniq {
                alts.push(format!("{{ apply ww{b}; assumption }}"));
            }
        }
        for r in &path.rins {
            alts.push(format!("{{ apply {r}; assumption }}"));
        }
        let unfold = format!(
            "unfold [{cname}_spec_def, {cname}_call_def, {}, {cname}_requires_def, reads_def, safe_def]",
            if site.unique.is_some() { "contract2_def" } else { "contract_def" }
        );
        let tfacts: String = (0..8).map(|j| format!("          have t{j} \"gz{n} {j} = $R ({a} {j})\" {{ apply gj; arith }}\n")).collect();
        let kfacts: String = (0..10)
            .filter(|y| *y != call.d)
            .map(|y| format!("          have k{y}_{n} \"k{n} {y} = $R {y}\" {{ apply kr{n}; arith }}\n          simp_keep k{y}_{n} [update_at, update_same{}]\n", path.prev))
            .collect();
        let cfacts: String = (0..8)
            .map(|j| format!("          have c{j}_{n} \"g{n} {j} = $R ({a} {j})\" {{ apply gj{n}; arith }}\n          simp_keep c{j}_{n} [update_at, update_same{}]\n", path.prev))
            .collect();
        let next = call.at + 124;
        let after = self.after(next, &new, "          ")?;
        Ok(fill(
            CALL,
            &[
                ("M", self.m.clone()),
                ("Z", self.z.clone()),
                ("A", a),
                ("D", call.d.to_string()),
                ("QF", qf),
                ("WHERE", format!("line {}: the requires of {} at this call", self.call_lines.get(ci).copied().unwrap_or(0), site.callee.trim_start_matches("pel_"))),
                ("BASE", path.base.clone()),
                ("PREV", path.prev.clone()),
                ("CODE", self.code.clone()),
                ("N", n.to_string()),
                ("TFACTS", tfacts),
                ("PICKS", picks),
                ("SPECUNFOLD", unfold),
                ("WIT", wits.join(" ")),
                ("SLICEALTS", alts.join(" | ")),
                ("DEFS", self.defs.clone()),
                ("ADEFS", self.adefs.clone()),
                ("KFACTS", kfacts),
                ("CFACTS", cfacts),
                ("K0", self.k0.clone()),
                ("H0", self.h0.clone()),
                ("ENSG", ensg),
                ("CLIST", clist),
                ("HW", hw),
                ("OUT", out),
                ("PICKM", pickm),
                ("WRITES", writes_proof),
                ("PERMS", self.perms.clone()),
                ("OUTPROOF", outproof),
                ("MEMOBODY", memobody),
                ("RINS", rins),
                ("AT", call.at.to_string()),
                ("NEXT", next.to_string()),
                ("AFTER", after),
                ("HAVES", self.haves(self.call_asserts.get(ci).map(|v| v.as_slice()).unwrap_or(&[]), path, &n.to_string(), "      ")),
            ],
        ))
    }

    fn sites_writes(&self) -> Vec<String> {
        self.callees.iter().map(|(f, _)| format!("pel_{}_writes", f.name)).collect()
    }
}

pub(crate) fn leaf_run(
    f: &FnDef,
    g: &Signature,
    name: &str,
    printed: &str,
    adefs: &str,
    leaf: Leaf,
    fin: &str,
    loops: &[(String, String, Option<(usize, usize)>)],
    stops: &[Option<usize>],
    marks: crate::direct::Marks,
) -> Res<String> {
    let body = parse_leaf(printed)?;
    if loops.len() != body.heads.len() {
        return Err("direct: loops in the source and in the code differ".into());
    }
    let mut slots = vec![];
    let mut unique = None;
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(b, _) => slots.push((*b, false, format!("v_{x}"))),
            Place::Unique(b, _) => {
                slots.push((*b, true, format!("v_{x}")));
                unique = Some(*b);
            }
            _ => {}
        }
    }
    let end = 4 * body.instrs.len();
    let mut records = vec![];
    for l in loops {
        let ens = match &l.2 {
            Some((d, v)) => Some((*d, post(f, &format!("{}{}", leaf.actual, leaf.written), &format!("(@K@ {v})"))?)),
            None => None,
        };
        records.push((l.0.clone(), l.1.clone(), ens));
    }
    let ctx = Ctx {
        name: name.to_string(),
        body: &body,
        sites: &[],
        callees: vec![],
        m: String::new(),
        z: String::new(),
        k0: "r".into(),
        h0: "h".into(),
        code: String::new(),
        perms: perms_of(g),
        end,
        slots: slots.clone(),
        unique,
        defs: adefs.to_string(),
        adefs: adefs.to_string(),
        params: f.params.iter().map(|(x, _)| (x.clone(), g.before[x].clone())).collect(),
        call_asserts: vec![],
        post_asserts: vec![],
        ret_asserts: vec![],
        leaf: Some(leaf),
        stops: stops.to_vec(),
        fin: fin.to_string(),
        marks: marks.0,
        lines: marks.1,
        call_lines: marks.2,
        loops: records,
        counter: std::cell::Cell::new(0),
    };
    let path = Path {
        last: None,
        base: "r".into(),
        prev: String::new(),
        vals: slots.iter().map(|s| s.2.clone()).collect(),
        rins: slots.iter().map(|s| format!("rin{}", s.0)).collect(),
        memo: None,
        heap: "h".into(),
        goal: format!("at u {fin}"),
        inside: vec![],
        through: vec![],
        roles: vec![],
        asserted: None,
    };
    let mut out = String::new();
    for (b, _, x) in &slots {
        out += &format!("  have rin{b} \"!i. i < r {} ==> h (r {b} + i) = {x} i\" {{ intro; auto }}\n", b + 1);
    }
    out += "  have mk0 \"0 = 0\" { arith }\n  at_state {\n";
    if let Some(leaf) = &ctx.leaf {
        for l in (0..ctx.body.heads.len()).rev() {
            if ctx.top(l) {
                out += &format!("  {}", ctx.enter_leaf(l, &path, leaf, 1)?);
            }
        }
    }
    Ok(out + &ctx.after(0, &path, "  ")? + " }")
}

fn fold_pickm(list: &[String]) -> String {
    match list {
        [] => String::new(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("(pickm {first} {})", fold_pickm(rest)),
    }
}

fn fold_pick(list: &[String]) -> String {
    match list {
        [] => String::new(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("(pick {first} {})", fold_pick(rest)),
    }
}

fn conslist(xs: &[String]) -> String {
    let mut out = "Nil".to_string();
    for x in xs.iter().rev() {
        let x = if x.contains(' ') { format!("({x})") } else { x.clone() };
        out = if out == "Nil" { format!("Cons {x} Nil") } else { format!("Cons {x} ({out})") };
    }
    out
}

pub fn proof(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed: &str) -> Res<String> {
    let f = declared(face)?;
    let g = signature(f)?;
    let name = format!("pel_{}", f.name);
    let _ = take_sites();
    let _ = take_events();
    let _ = take_loops();
    let _ = crate::lower::take_lines();
    let text = caller(face, theirs, items)?;
    let (main, marks) = crate::direct::marks(&name, "prog", &text, printed)?;
    let printed = main.as_str();
    let loops = take_loops();
    let sites = take_sites();
    let events = take_events();
    let (mut call_asserts, mut ret_asserts) = (vec![], vec![]);
    let mut stack: Vec<(Vec<String>, Option<usize>, Vec<String>)> = vec![];
    let mut pending: Vec<String> = vec![];
    let mut guards: Vec<String> = vec![];
    let mut last: Option<usize> = None;
    let mut calls_seen = 0;
    let mut after_call: Vec<Vec<String>> = vec![];
    let mut fresh = false;
    for e in &events {
        match e {
            Event::Assert => {}
            Event::Call => {
                call_asserts.push(std::mem::take(&mut pending));
                last = Some(calls_seen);
                calls_seen += 1;
                after_call.push(vec![]);
            }
            Event::Return => ret_asserts.push((last, guards.clone(), std::mem::take(&mut pending))),
            Event::Branch(c) => {
                stack.push((pending.clone(), last, guards.clone()));
                guards.push(c.clone());
            }
            Event::Join => {
                let (p, l, g) = stack.pop().unwrap_or_default();
                (pending, last, guards) = (p, l, g);
            }
            Event::Other => {}
        }
        fresh = matches!(e, Event::Call) || (fresh && matches!(e, Event::Assert));
    }
    let body = parse_body(printed)?;
    if loops.len() != body.heads.len() {
        return Err(format!("direct: {} loops in the source and {} in the code", loops.len(), body.heads.len()));
    }
    if body.rets.len() + 1 != ret_asserts.len() {
        return Err(format!("direct: {} returns in the source and {} in the code", ret_asserts.len(), body.rets.len() + 1));
    }
    if body.calls.len() != sites.len() {
        return Err(format!("direct: {} calls in the source and {} in the code", sites.len(), body.calls.len()));
    }
    let mut callees = vec![];
    for t in theirs.iter().filter(|t| t.iter().any(|i| matches!(i, Item::Fn(_)))) {
        let c = declared(t)?;
        callees.push((c, signature(c)?));
    }
    let writes: Vec<String> = callees.iter().map(|(c, _)| format!("pel_{}_writes", c.name)).collect();
    let specs: Vec<String> = callees.iter().map(|(c, _)| format!("pel_{}_spec", c.name)).collect();
    let (m, z) = (fold_pickm(&writes), fold_pick(&specs));
    let size = 4 * body.instrs.len();
    let end = 56 + size;
    let v = body.v;
    let perms = perms_of(&g);
    let code = format!("(dfunc {name}_inner {v})");
    let k0 = format!("(UPDATE (UPDATE r 31 sp) 29 (q + size {code}))");
    let h0 = "(pushed frame_regs 0 (UPDATE r 31 sp) h)".to_string();
    let gb = format!(
        "p1 = q + {end} /\\ Q (k {v}) h1 /\\ (!y. outer y ==> k y = {k0} y) /\\ (!x. ~(sp <= x + n /\\ x < sp) /\\ ~owned {perms} (lens r) r x ==> h1 x = {h0} x)"
    );
    let gpred = format!("(\\k z1 c1 p1 h1. {gb})");
    let (_, _, actual) = given(f, &g);
    let actual = actual.join(" ");
    let mut slots = vec![];
    let mut unique = None;
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(b, _) => slots.push((*b, false, format!("v_{x}"))),
            Place::Unique(b, _) => {
                slots.push((*b, true, format!("v_{x}")));
                unique = Some(*b);
            }
            _ => {}
        }
    }
    let qt = "(Q:num -> (num -> num) -> bool)";
    let cq = match unique {
        Some(u) => format!(
            "!w v. {} ==> (!h1. (!i. i < r {} ==> h1 (r {u} + i) = w i) ==> {qt} v h1)",
            post(f, &format!("{actual} w"), "v")?,
            u + 1
        ),
        None => format!("!v. {} ==> (!h1. {qt} v h1)", post(f, &actual, "v")?),
    };
    let mut known_all: Vec<&[Item]> = vec![known, face, items];
    for t in theirs {
        known_all.push(t);
    }
    let specs_defs = unfolds(&known_all);
    let ens: String = callees.iter().map(|(c, _)| format!("pel_{}_ensures_def, ", c.name)).collect();
    let _ = specs_defs;
    let defs = format!("{ens}{name}_requires_def");
    let adefs = format!("{}{ens}{name}_requires_def", clear(&known_all));
    let mut slices = String::new();
    for (b, uniq, x) in &slots {
        let pairs = [("B", b.to_string()), ("L", (b + 1).to_string()), ("X", x.clone()), ("H0", h0.clone())];
        slices += &fill(SLICE, &pairs);
        if *uniq {
            slices += &fill(WW, &pairs);
        }
    }
    let owned = match unique {
        Some(u) => fill(OWNED, &[("U", u.to_string()), ("U1", (u + 1).to_string()), ("PERMS", perms.clone())]),
        None => format!("    have no \"~{name}_writes r q'\" {{ apply {name}_reads_only }}\n    unfold_at no [{name}_writes_def]\n    absurd"),
    };
    let ctx = Ctx {
        name: name.clone(),
        body: &body,
        sites: &sites,
        callees,
        m: m.clone(),
        z: z.clone(),
        k0: k0.clone(),
        h0: h0.clone(),
        code: code.clone(),
        perms: perms.clone(),
        end,
        slots: slots.clone(),
        unique,
        defs,
        adefs,
        params: f.params.iter().map(|(x, _)| (x.clone(), g.before[x].clone())).collect(),
        call_asserts,
        post_asserts: after_call,
        ret_asserts,
        leaf: None,
        stops: vec![],
        fin: String::new(),
        marks: marks.0,
        lines: marks.1,
        call_lines: marks.2,
        loops: loops
            .iter()
            .map(|l| {
                let ens = match (&l.2, unique) {
                    (Some((d, v)), Some(u)) => Some((*d, post(f, &format!("{actual} (\\i. @H@ (r {u} + i))"), &format!("(@K@ {v})"))?)),
                    (Some((d, v)), None) => Some((*d, post(f, &actual, &format!("(@K@ {v})"))?)),
                    (None, _) => None,
                };
                Ok((l.0.clone(), l.1.clone(), ens))
            })
            .collect::<Res<_>>()?,
        counter: std::cell::Cell::new(0),
    };
    let path = Path {
        last: None,
        base: k0.clone(),
        prev: String::new(),
        vals: slots.iter().map(|s| s.2.clone()).collect(),
        rins: slots.iter().map(|s| format!("rin{}", s.0)).collect(),
        memo: None,
        heap: h0.clone(),
        goal: format!("at u {gpred}"),
        inside: vec![],
        through: vec![],
        roles: vec![],
        asserted: None,
    };
    let _ = &path.heap;
    let rest = ctx.after(56, &path, "        ")?;
    Ok(fill(
        MAIN,
        &[
            ("NAME", name),
            ("BODY", conslist(&body.instrs)),
            ("CODE", code),
            ("SIZE", size.to_string()),
            ("M", m),
            ("Z", z),
            ("PERMS", perms),
            ("V", v.to_string()),
            ("END", end.to_string()),
            ("K0", k0),
            ("H0", h0),
            ("CQ", cq),
            ("SLICES", slices),
            ("G", gpred),
            ("GB", gb),
            ("OWNED", owned),
            ("REST", rest),
        ],
    ))
}
