use super::{behavior, rename, system, Part, Writer};
use crate::flow::{build, Behavior, LinuxEntry};
use crate::model::declare;
use crate::parse::{self, Kernel};
use std::collections::HashMap;
use std::fmt::Write;

const EVENTS: &str = include_str!("../../../proof/events.thy");

pub fn events(src: &str) -> Result<Behavior, String> {
    Ok(select(src, None, None, false)?.0)
}

pub fn process(src: &str, entry: LinuxEntry) -> Result<Behavior, String> {
    Ok(select(src, None, Some(entry), false)?.0)
}

pub fn prefixes(src: &str, entry: Option<LinuxEntry>) -> Result<Behavior, String> {
    Ok(select(src, None, entry, true)?.0)
}

pub(super) fn payment(prefixes: bool) -> &'static str {
    if prefixes {
        "monitored"
    } else {
        "credited"
    }
}

pub(super) fn proofs() -> &'static str {
    let at = EVENTS.find("define notes ").unwrap();
    &EVENTS[at..]
}

pub(super) fn select(
    src: &str,
    emitted: Option<&[Part]>,
    launch: Option<LinuxEntry>,
    prefixes: bool,
) -> Result<(Behavior, Vec<behavior::Execution>), String> {
    let mut root = parse::observed(src, prefixes)?;
    crate::flow::prefix::expand(&mut root);
    if root.system.is_some() || !root.effects || root.helpers.is_empty() {
        return Err("choose a function that calls system declarations".into());
    }
    for part in root.helpers.iter().chain([&root]) {
        let sig = &part.signature;
        if part.decreases.is_some()
            || part.team.is_some()
            || !part.pages.is_empty()
            || !part.locals.is_empty()
            || !part.tables.is_empty()
            || sig.cleared
            || sig.crew().is_some()
            || sig.stack.is_some()
            || !sig.words.is_empty()
            || sig.stacked() != 0
            || !sig.returned.is_empty()
            || !sig.beside.all.is_empty()
            || sig
                .buffers
                .iter()
                .any(|b| b.ghost || b.shade() || b.stream())
            || sig
                .scalars
                .iter()
                .any(|v| v.shade() || v.width.narrow().is_some())
        {
            return Err(
                "event rules need direct arguments and no private stack, tables or ghost state"
                    .into(),
            );
        }
    }
    let count = root.helpers.len() + 1;
    if emitted.is_some_and(|parts| parts.len() != count) {
        return Err("an event proof needs the helper calls in the ordinary code".into());
    }
    let mut calls = Vec::new();
    let mut spent = Vec::new();
    let mut family = behavior::EventPaths::default();
    let mut paths = Vec::with_capacity(count);
    let mut rules = String::new();
    let mut final_body = None;
    for (index, part) in root.helpers.iter().chain([&root]).enumerate() {
        let actual = emitted.map(|parts| &parts[index]);
        if actual.is_some_and(|p| {
            p.law.name != part.name
                || p.system.is_some() != part.system.is_some()
                || p.acts() != part.effects
        }) {
            return Err("an event proof needs matching calls and helper effects".into());
        }
        if let Some(sys) = &part.system {
            if part.results().len() != 2 {
                return Err("expected a value and an error from a system call".into());
            }
            calls.push((index + 1, build::contract(part, true)?, declare(part)?, sys));
            family.system(part);
            spent.push(prefixes);
            paths.push(behavior::Execution::default());
        } else {
            let private = index < root.helpers.len();
            let body = build::unoptimized_calls(part, &root.helpers[..index], private, &spent)?;
            spent.push(prefixes && body.graph.passes(body.graph.order[0], None));
            if !prefixes
                && body
                    .graph
                    .order
                    .iter()
                    .any(|&k| body.graph.blocks[k].endless)
            {
                return Err(
                    "event loops need a decreasing source measure, independent of the system clock"
                        .into(),
                );
            }
            let fused = actual.map(|p| super::fused(&p.code)).unwrap_or_default();
            let mut path = family.member(part, &body, private, actual.map(|p| &p.flow), &fused)?;
            rules.push_str(&std::mem::take(&mut path.rules));
            paths.push(path);
            if !private {
                final_body = Some(body);
            }
        }
    }
    let body = final_body.ok_or("missing event caller")?;
    let kernel = calls
        .first()
        .ok_or("choose a function that calls system declarations")?
        .3
        .kernel;
    if calls.iter().any(|(_, _, _, s)| s.kernel != kernel) {
        return Err("a program uses one kernel".into());
    }
    let law = declare(&root)?;
    let mut before = law.library.definitions.clone();
    before.push_str(&EVENTS[..EVENTS.len() - proofs().len()]);
    let parts = calls
        .iter()
        .map(|(tag, flow, law, sys)| (*tag, flow, law, *sys));
    before.push_str(&system::protocol(parts));
    for (tag, ..) in &calls {
        writeln!(
            before,
            r#"define waiting_{tag} (sent:num -> num) (h:num -> num) (prior:journal) (trail:journal) (u:num -> num) (m:num -> num) =
  trail = prior /\ m = h /\ asked{tag} sent u;
define emitted{tag} (log:journal) (sent:num -> num) (h:num -> num) v e m later =
  ?k. asked{tag} sent k /\ gives{tag} sent h v e m /\ later = Replied log k h v e m;"#
        )
        .unwrap();
    }
    before.push_str(&rules);
    let admitted = law.admitted();
    let promise = law.published(&law.clauses());
    let ended = system::published(&body.graph);
    let extra = ended.formals;
    let mut names = HashMap::from([("after".to_string(), "m".to_string())]);
    for k in body.graph.replies() {
        names.insert(super::plain(super::Slot::Answer(k)), super::answer(k));
    }
    let values = names.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    let returned = rename(&values, &paths.last().unwrap().finish);
    let expected = ended.expected;
    let law = kernel.answer();
    let pay = payment(prefixes);
    let claim = format!(
        "conforms_events {pay} waiting {} legal reply {law} admitted expected image",
        kernel.ring()
    );
    let reference = format!(
        r#"{before}define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {admitted};
define agreed (r:num -> num) (h:num -> num) (answer:num) {extra}(after:num -> num) = {promise};
define expected (r:num -> num) (h:num -> num) (log:journal) t = {expected} /\ {returned};
define request image = (!R W. responds legal reply {law} R W /\ funded {pay} reply {law} R W) ==> {claim};
"#
    );
    let meaning = ended.meaning;
    let guarantee = match launch {
        Some(entry) => super::process::demand(&root, kernel, entry, &claim, pay)?,
        None => format!("define guaranteed image = {claim};\n"),
    };
    let demands = format!(
        r#"define laws (r:num -> num) (h:num -> num) (answer:num) (after:num -> num) = {meaning};
define possible = ?r h. admitted (\i. T) (\i. T) r h;
{guarantee}define offered = !image. request image ==> guaranteed image;
define answered = answerable legal reply {law};
define safe_steps = possible /\ answered;
define definition_ok = safe_steps /\ offered;
"#
    );
    Ok((
        Behavior {
            name: root.name,
            reference,
            demands,
        },
        paths,
    ))
}

pub(super) fn ready(kernel: Kernel, parts: &[Part], pay: &str) -> String {
    let law = kernel.answer();
    let definitions = parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.system.is_some())
        .map(|(i, _)| format!("asked{}_def", i + 1))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        r#"
theorem event_witness: !R W. responds legal reply {law} R W
proof
  unfold [responds_def]; intro
  have paid "0 < credited r 1000" {{ simp [credited_def, UPDATE_def]; arith }}
  have enough "legal R W (credited r) h" {{ have same "legal R W (credited r) h = legal R W r h" {{ simp [legal_def, {definitions}, credited_def, UPDATE_def] }}; rewrite [same]; assumption }}
  have all "answerable legal reply {law}" {{ have known "answered" {{ apply answered_valid }}; unfold_at known [answered_def]; assumption }}
  unfold_last [answerable_def]
  have one "?w v d m. reply R W (credited r) h w v 0 m /\ (!q. ~W q ==> m q = h q) /\ {law} (credited r) v 0 w d" {{ apply all >> assumption }}
  cases one
  exists "w"; exists "v"; exists "0"; exists "m"; exists "d"
  split
  {{ have sent "reply R W (credited r) h w v 0 m" {{ assumption }}
     have same "reply R W (credited r) h w v 0 m = reply R W r h w v 0 m" {{ simp [reply_def, {definitions}, credited_def, UPDATE_def] }}; unfold_at sent [same]; assumption }}
  {{ split >> assumption }}
qed

theorem event_ready: !R W. responds legal reply {law} R W /\ funded {pay} reply {law} R W
proof
  intro; split {{ apply event_witness }}
  unfold [funded_def]; intro
  have permitted "{law} (credited r) v e w d" {{ assumption }}
  unfold_at permitted [{law}_def]
  split
  {{ have same "reply R W r h (UPDATE w 1000 n) v e m = reply R W r h w v e m" {{ simp [reply_def, UPDATE_def] }}
     rewrite [same]; assumption }}
  unfold [{law}_def]
  split {{ have result "UPDATE w 1000 n 0 = w 0" {{ simp [UPDATE_def] }}; rewrite [result]; assumption }}
  split
  {{ intro
     have other "~(i = 1000)" {{ intro; have g "ghost i" {{ unfold [ghost_def]; left; assumption }}; absurd }}
     have kept "w i = credited r i" {{ apply h5 >> assumption }}
     simp [UPDATE_def, other, kept, {pay}_def, credited_def] }}
  {{ simp [UPDATE_def]; assumption }}
qed
"#
    )
}

impl Writer<'_> {
    pub(super) fn prior(&self) -> &'static str {
        if self.behavior.private_history {
            " prior"
        } else {
            ""
        }
    }

    pub(super) fn prior_type(&self) -> &'static str {
        if self.behavior.private_history {
            " (prior:journal)"
        } else {
            ""
        }
    }

    pub(super) fn journal(&self) -> &'static str {
        if self.behavior.events {
            " log"
        } else {
            ""
        }
    }

    pub(super) fn journal_type(&self) -> &'static str {
        if self.behavior.events {
            " (log:journal)"
        } else {
            ""
        }
    }

    pub(super) fn opening_run(&self) -> &'static str {
        if self.behavior.events && self.top {
            "start_events NoEvents"
        } else if self.behavior.private_history {
            "start_events prior"
        } else {
            "returns f R W"
        }
    }

    pub(super) fn event_contract(
        &mut self,
        tag: usize,
        formals: &str,
        names: &str,
        ends: &[String],
    ) {
        let (prefix, history, trail, post) = if self.top {
            ("", " (log:journal)", " log", String::new())
        } else if self.behavior.private_history {
            (
                " (prior:journal)",
                " (prior:journal) (log:journal)",
                " prior log",
                String::new(),
            )
        } else {
            (
                " (prior:journal)",
                "",
                "",
                format!(" /\\ emitted{tag} prior r h {names} m log"),
            )
        };
        writeln!(self.out,r#"
define need{tag} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {} /\ r 30 < WORD;
define give{tag} (r:num -> num) (h:num -> num) {formals}(after:num -> num){history} = {};
define done{tag}{prefix} (r:num -> num) (h:num -> num) (log:journal) s = ?{names} m. settles s (\u. {}) m (r 30) /\ give{tag} r h {names} m{trail}{post};"#,
            self.law.entry(),self.offered().join(" /\\ "),ends.join(" /\\ ")).unwrap();
    }
}
