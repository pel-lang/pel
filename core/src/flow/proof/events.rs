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

fn definitions(tabled: bool) -> &'static str {
    let next = if tabled {
        "define notes "
    } else {
        "define conforms_events_data "
    };
    EVENTS.split_once(next).unwrap().0
}

pub(super) fn proofs(tabled: bool) -> &'static str {
    let all = &EVENTS[definitions(true).len()..];
    if tabled {
        all
    } else {
        all.split_once("\ntheorem implements_events_data:")
            .unwrap()
            .0
    }
}

pub(super) fn select(
    src: &str,
    emitted: Option<&[Part]>,
    launch: Option<LinuxEntry>,
    prefixes: bool,
) -> Result<(Behavior, Vec<behavior::Execution>, Vec<usize>), String> {
    let mut root = parse::observed(src, prefixes)?;
    crate::flow::prefix::expand(&mut root);
    if root.system.is_some() || !root.effects || root.helpers.is_empty() {
        return Err("choose a function that calls system declarations".into());
    }
    let all = root.helpers.iter().chain([&root]);
    let tabled = all.clone().any(|part| !part.tables.is_empty());
    if launch.is_some() && tabled {
        return Err("a process proof needs an entry without embedded tables".into());
    }
    for (index, part) in all.enumerate() {
        let sig = &part.signature;
        let internal = index < root.helpers.len() && part.system.is_none();
        if internal && sig.stacked() != 0 {
            sig.validate()?;
        }
        if part.decreases.is_some()
            || part.team.is_some()
            || !part.pages.is_empty()
            || !part.locals.is_empty()
            || sig.cleared
            || sig.crew().is_some()
            || sig.stack.is_some()
            || !sig.words.is_empty()
            || (!internal && sig.stacked() != 0)
            || !sig.returned.is_empty()
            || !sig.beside.all.is_empty()
            || sig
                .buffers
                .iter()
                .any(|b| b.shade() || (b.ghost && !b.table()))
            || sig
                .scalars
                .iter()
                .any(|v| v.shade() || (!internal && v.width.narrow().is_some()))
        {
            return Err(
                "event rules need direct arguments and no private stack or ghost state".into(),
            );
        }
    }
    let count = root.helpers.len() + 1;
    let mut remaining = emitted.unwrap_or_default().iter().peekable();
    let mut calls = Vec::new();
    let mut spent = Vec::new();
    let mut family = behavior::EventPaths::default();
    let mut paths = Vec::with_capacity(count);
    let mut rules = String::new();
    for (index, part) in root.helpers.iter().chain([&root]).enumerate() {
        let private = index < root.helpers.len();
        let actual = remaining.next_if(|p| p.law.name == part.name);
        if actual.is_some_and(|p| {
            p.system.is_some() != part.system.is_some() || p.acts() != part.effects
        }) || emitted.is_some() && actual.is_none() && (part.effects || !private)
        {
            return Err("an event proof needs matching calls and helper effects".into());
        }
        if let Some(sys) = &part.system {
            if part.results().len() != 2 {
                return Err("expected a value and an error from a system call".into());
            }
            calls.push((index + 1, declare(part)?, sys));
            family.system(part, build::contract(part, true)?);
            spent.push(prefixes);
            paths.push(behavior::Execution::default());
        } else {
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
            let mut path = family.member(part, body, private, actual.map(|p| &p.flow), &fused)?;
            rules.push_str(&std::mem::take(&mut path.rules));
            if emitted.is_none() || actual.is_some() {
                paths.push(path);
            }
        }
    }
    if remaining.next().is_some() {
        return Err("an event proof needs matching calls and helper effects".into());
    }
    let kernel = calls
        .first()
        .ok_or("choose a function that calls system declarations")?
        .2
        .kernel;
    if calls.iter().any(|(_, _, s)| s.kernel != kernel) {
        return Err("a program uses one kernel".into());
    }
    let mut law = declare(&root)?;
    if tabled {
        law = behavior::literals::public(&root, &law)?;
    }
    let mut before = law.library.definitions.clone();
    before.push_str(definitions(tabled));
    let parts = calls
        .iter()
        .map(|(tag, law, sys)| (*tag, family.graph(tag - 1), law, *sys));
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
    let graph = family.graph(root.helpers.len());
    let ended = system::published(graph);
    let extra = ended.formals;
    let mut names = HashMap::from([("after".to_string(), "m".to_string())]);
    for k in graph.replies() {
        names.insert(super::plain(super::Slot::Answer(k)), super::answer(k));
    }
    let values = names.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
    let returned = rename(&values, &paths.last().unwrap().finish);
    let expected = ended.expected;
    let law = kernel.answer();
    let pay = payment(prefixes);
    let kind = if tabled { "_data" } else { "" };
    let claim = format!(
        "conforms_events{kind} {pay} waiting {} legal reply {law} admitted expected image",
        kernel.ring()
    );
    let request = format!(
        "(!R W. responds legal reply {law} R W /\\ funded {pay} reply {law} R W) ==> {claim}"
    );
    let request = match launch.and_then(|e| e.arguments) {
        Some(args) => args.request(&request),
        None => format!("define request image = {request};\n"),
    };
    let reference = format!(
        r#"{before}define admitted (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {admitted};
define agreed (r:num -> num) (h:num -> num) (answer:num) {extra}(after:num -> num) = {promise};
define expected (r:num -> num) (h:num -> num) (log:journal) t = {expected} /\ {returned};
{request}"#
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
        family.retained,
    ))
}

pub(super) fn ready(
    kernel: Kernel,
    parts: &[Part],
    number: impl Fn(usize) -> usize,
    pay: &str,
) -> String {
    let law = kernel.answer();
    let definitions = parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.system.is_some())
        .map(|(i, _)| format!("asked{}_def", number(i)))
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
        source: usize,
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
                format!(" /\\ emitted{source} prior r h {names} m log"),
            )
        };
        writeln!(self.out,r#"
define need{tag}{} (R:num -> bool) (W:num -> bool) (r:num -> num) (h:num -> num) = {} /\ r 30 < WORD;
define give{tag} (r:num -> num) (h:num -> num) {formals}(after:num -> num){history} = {};
define done{tag}{prefix} (r:num -> num) (h:num -> num) (log:journal) s = ?{names} m. settles s (\u. {}) m (r 30) /\ give{tag} r h {names} m{trail}{post};"#,
            self.spots(),self.law.entry(),self.offered().join(" /\\ "),ends.join(" /\\ ")).unwrap();
    }
}
