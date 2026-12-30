use super::{Writer, TRY};
use crate::flow::{blocks::VectorLoop, plain, Claim, End, Fact, Item, Node, Slot, Term};
use crate::model::{Cmp, Reason, Region, Size};
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone, Copy)]
struct Change {
    old: usize,
    region: Region,
    at: Term,
    value: Term,
    size: Size,
}

impl Writer<'_> {
    pub(super) fn spans(&mut self) -> Result<(), String> {
        if self.behavior.at.is_empty() {
            return Ok(());
        }
        let mut packed = false;
        for (top, group) in self.flow.vector_loops.clone() {
            let h = group.header;
            let routes = self.flow.loop_paths(h, true);
            let [route] = routes.as_slice() else {
                continue;
            };
            let Some((_, guards)) = route.facts.split_first() else {
                continue;
            };
            let own = self.flow.blocks[h].params[group.index];
            if guards.iter().any(|&fact| {
                self.flow
                    .scope(fact)
                    .iter()
                    .any(|&p| p != own && self.flow.blocks[h].params.contains(&p))
            }) {
                continue;
            }
            let change = if let Some(old) = self.flow.blocks[h].fresh {
                let Some(after) = self.flow.blocks[route.at].left else {
                    continue;
                };
                let Node::Store(before, region, at, value, size) = self.flow.node(after) else {
                    continue;
                };
                if self.flow.node(before) != Node::Param(old)
                    || !guards.is_empty()
                    || self.flow.free[value.0].contains(&old)
                    || self.flow.free[at.0].contains(&old)
                {
                    continue;
                }
                if size != Size::Byte && !packed {
                    self.out.push_str(include_str!("../../../proof/span.thy"));
                    packed = true;
                }
                Some(Change {
                    old,
                    region,
                    at,
                    value,
                    size,
                })
            } else {
                None
            };
            self.span(top, &group, route.at, guards, change)?;
        }
        Ok(())
    }

    fn span(
        &mut self,
        top: usize,
        group: &VectorLoop,
        last: usize,
        guards: &[Fact],
        change: Option<Change>,
    ) -> Result<(), String> {
        let (h, index) = (group.header, group.index);
        let (zone, zoned) = self.zone();
        let vars = self.typed_vars(h);
        let params = self.flow.blocks[h].params.clone();
        let own = params[index];
        let (high, _) = self.flow.blocks[h]
            .rank
            .ok_or("missing scalar loop bound")?;
        let high = self.flow.show(high, &plain);
        let x = plain(Slot::Param(own));
        let other = |slot: Slot| match slot {
            Slot::Param(p) if params.contains(&p) || change.is_some_and(|s| s.old == p) => {
                format!("last{p}")
            }
            slot => plain(slot),
        };
        let y = other(Slot::Param(own));
        let mut typed = params
            .iter()
            .map(|&p| format!(" (last{p}:num)"))
            .collect::<String>();
        let mut final_args = params
            .iter()
            .map(|&p| format!(" \"last{p}\""))
            .collect::<String>();
        if let Some(change) = change {
            let id = change.old;
            write!(typed, " (last{id}:num -> num)").unwrap();
            write!(final_args, " \"last{id}\"").unwrap();
        }
        let (admitted, opened) = (self.admitted(), self.opened());
        let (ghosts, frame) = (self.ghosts(), self.given());
        let mut facts = self.known(h);
        if self.flow.blocks[group.outer].targets() == [top] {
            facts.claims.retain(|claim| {
                let used = self.flow.claim_scope(claim);
                !self.flow.blocks[top].owned().any(|p| used.contains(&p))
            });
        }
        let initial = facts.texts(self.flow, &plain);
        let after = facts.texts(self.flow, &other);
        let result = self.reach(h, &other).ok_or("missing scalar destination")?;
        let mut premises = vec![format!("{admitted} R W r h")];
        premises.extend(initial);
        premises.push(self.behavior.at[&h].clone());
        premises.extend(after.clone());
        premises.push(format!("({y} <= {high})"));
        let mut permission = String::new();
        let mut use_guard = Vec::new();
        for (i, &guard) in guards.iter().enumerate() {
            let at = |slot: Slot| {
                if slot == Slot::Param(own) {
                    "point".into()
                } else {
                    plain(slot)
                }
            };
            let body = self.flow.state(guard, &at);
            let rule = format!("(!point. {x} <= point ==> point < {y} ==> {body})");
            premises.push(rule.clone());
            writeln!(permission, "    have permit{i} \"{rule}\" {{ assumption }}").unwrap();
            use_guard.push(format!("{{ intro; apply permit{i} \"point\" >> arith }}"));
        }
        let mut exact = String::new();
        let mut extra = String::new();
        let mut equal = String::new();
        if let Some(change) = change {
            let Change {
                old,
                region,
                at,
                value,
                size,
            } = change;
            let prior = plain(Slot::Param(old));
            let target = other(Slot::Param(old));
            let cursor = self.flow.place(region, at, &plain);
            let end = self.flow.place(region, at, &other);
            let current = |slot: Slot| {
                if slot == Slot::Param(own) {
                    "point".to_string()
                } else {
                    plain(slot)
                }
            };
            let address = self.flow.place(region, at, &current);
            let scalar = self.flow.show(value, &current);
            let before = format!("(!cell. cell < {cursor} ==> {target} cell = {prior} cell)");
            let beyond = format!("(!cell. {end} <= cell ==> {target} cell = {prior} cell)");
            let width = size.bytes();
            let reading = if size == Size::Byte {
                target.clone()
            } else {
                format!("load {width} {target}")
            };
            let inside = format!(
                "(!point. {x} <= point ==> point < {y} ==> {reading} {address} = {scalar})"
            );
            premises.extend([before.clone(), beyond.clone(), inside.clone()]);
            let binding=format!("    have lower \"{before}\" {{ assumption }}\n    have upper \"{beyond}\" {{ assumption }}\n");
            writeln!(
                permission,
                "{binding}    have across \"{inside}\" {{ assumption }}"
            )
            .unwrap();
            exact=format!("{binding}    have equal{old} \"{target} = {prior}\" {{ ext; cases \"x < {cursor}\" {{ apply lower \"x\"; arith }} {{ apply upper \"x\"; arith }} }}\n");
            equal = format!("equal{old}");
            let head = self.flow.show(value, &plain);
            extra=format!("    have start \"{reading} {cursor} = {head}\" {{ apply across \"{x}\" >> arith }}\n");
            if size == Size::Byte {
                use_guard.push(format!(r#"{{ intro; rewrite [put_def, put_apply]; cases "cell = {cursor}" {{ have hit "cell = {cursor}" {{ assumption }}; simp [hit,start] }} {{ have kept "{target} cell = {prior} cell" {{ {{ apply lower "cell"; arith }} | {{ apply upper "cell"; arith }} }}; simp [kept] }} }}"#));
            } else {
                let base = plain(Slot::Arg(region.0));
                let len = self.law.signature.room(region);
                let mask = self.mask();
                let place = format!("(store {width} {prior} {cursor} {head})");
                writeln!(extra,"    have bytes \"ordinary {base} ({len}) {target}\" {{ apply live_span \"{mask}\" \"{base}\" \"{len}\" \"h\" >> assumption }}").unwrap();
                writeln!(extra,"    have low \"!cell. cell < {cursor} + {width} ==> {target} cell = {place} cell\" {{ intro; apply prefix_store \"{width}\" \"{target}\" \"{prior}\" \"{cursor}\" \"{head}\" {{ assumption }} {{ assumption }} {{ intro; have pos \"{base} + DIFF q {base} = q\" {{ diffs; arith }}; have readable \"{target} ({base} + DIFF q {base}) < 256\" {{ apply typed_at \"{base}\" \"{len}\" {{ assumption }} {{ diffs; arith }} }}; unfold_at readable [pos]; assumption }} {{ assumption }} }}").unwrap();
                use_guard.push("{ intro; apply low \"cell\"; arith }".into());
                use_guard.push(format!("{{ intro; have off \"{place} cell = {prior} cell\" {{ apply store_outside; right; arith }}; rewrite [off]; apply upper \"cell\"; arith }}"));
            }
            use_guard.push("{ intro; apply across \"point\" >> arith }".into());
        }
        let retry = if use_guard.is_empty() {
            TRY.to_string()
        } else {
            format!(
                "{{ assumption | arith | {} | {{ diffs; arith }} | simp }}",
                use_guard.join(" | ")
            )
        };
        let stem = format!(
            "!{zone}R W{ghosts} (r:num -> num) (h:num -> num){vars}{typed}. {}",
            premises.join(" ==> ")
        );
        let statement = |n: &str| format!("{stem} ==> ({x} + {n} = {y}) ==> {result}");

        let mut same = format!("    have equal{own} \"{y} = {x}\" {{ arith }}\n");
        let mut names = vec![format!("equal{own}")];
        if change.is_some() {
            same.push_str(&exact);
            names.push(equal);
        }
        if params.len() > 1 {
            for (i, claim) in after.iter().enumerate() {
                if claim
                    .split(|c: char| !c.is_ascii_alphanumeric())
                    .any(|v| v == y)
                {
                    writeln!(same, "    have end{i} \"{claim}\" {{ assumption }}\n    unfold_at end{i} [equal{own}]").unwrap();
                }
            }
            for &p in &params {
                if p != own {
                    let start = plain(Slot::Param(p));
                    writeln!(same, "    have equal{p} \"last{p} = {start}\" {TRY}").unwrap();
                    names.push(format!("equal{p}"));
                }
            }
        }

        let map = self
            .flow
            .edges(h)
            .into_iter()
            .find(|e| e.0 == last)
            .ok_or("missing scalar update")?
            .1;
        let value = |p: usize| {
            map.get(&p)
                .map_or_else(|| plain(Slot::Param(p)), |&x| self.flow.show(x, &plain))
        };
        let advanced = self
            .reach(h, &|slot| match slot {
                Slot::Param(p) => value(p),
                other => plain(other),
            })
            .ok_or("missing scalar update state")?;
        let actual = self.scope[&h]
            .iter()
            .map(|&p| format!(" \"{}\"", value(p)))
            .collect::<String>();
        let mut route = vec![last];
        while let Some(&k) = route.last().filter(|&&k| k != h) {
            route.push(self.flow.blocks[k].above.ok_or("missing scalar path")?);
        }
        route.reverse();
        let mut lines = Vec::new();
        let mut k = h;
        for &to in route.iter().skip(1).chain(std::iter::once(&h)) {
            lines.extend(self.opening(k, &mut facts)?);
            if to != h {
                let via = self.flow.blocks[to].via.ok_or("missing scalar branch")?;
                let text = self.flow.state(via, &plain);
                let via_proof = if let Some(i) = guards.iter().position(|&guard| guard == via) {
                    format!("{{ apply permit{i} \"{x}\" >> arith }}")
                } else {
                    TRY.into()
                };
                lines.push(format!("have path{to} \"{text}\" {via_proof}"));
                facts.claims.push(via.into());
            }
            let step = self
                .behavior
                .step
                .get(&(k, to))
                .ok_or("missing scalar edge")?;
            let reached = if to == h {
                &advanced
            } else {
                self.behavior
                    .edges
                    .get(&(k, to))
                    .ok_or("missing scalar state")?
            };
            lines.push(format!("have visit{to} \"{reached}\" {{ {step} }}"));
            k = to;
        }

        let passed = format!("{zoned} \"R\" \"W\"{frame} \"r\" \"h\"");
        let steps = lines.join("\n    ");
        self.out.push_str(&std::mem::take(&mut self.lemmas));
        writeln!(self.out, "\ntheorem span_path{h}: !n. {}\nproof\n  apply num_induct\n  {{ intro\n{same}    rewrite [{}]; assumption }}\n  {{ intro\n    have past \"{}\" {{ assumption }}\n    have maxword \"WORD = 18446744073709551616\" {{ simp [WORD_def] }}\n    have allowed \"{admitted} R W r h\" {{ assumption }}\n    unfold_at allowed [{opened}]\n{permission}{extra}    {steps}\n    apply past{passed}{actual}{final_args} >> {retry} }}\nqed",statement("n"),names.join(", "),statement("n")).unwrap();
        let live = &self.flow.blocks[top].params;
        let changed = self.flow.blocks[h].fresh.zip(self.flow.blocks[top].fresh);
        let now = self.scope[&h]
            .iter()
            .map(|&p| {
                let id = changed
                    .filter(|&(old, _)| p == old)
                    .map(|(_, next)| next)
                    .unwrap_or_else(|| params.iter().position(|&q| q == p).map_or(p, |i| live[i]));
                format!(" \"{}\"", plain(Slot::Param(id)))
            })
            .collect::<String>();
        let start = plain(Slot::Param(live[index]));
        let start_id = live[index];
        for b in self.flow.order.clone() {
            let End::Jump(target, args) = self.flow.blocks[b].end.clone() else {
                continue;
            };
            if (target != top && target != h)
                || b == last
                || self.behavior.at.get(&b) != self.behavior.at.get(&top)
            {
                continue;
            }
            let goals = args
                .iter()
                .map(|&v| self.flow.show(v, &plain))
                .collect::<Vec<_>>();
            let stop = &goals[index];
            if self.flow.node(args[index]) == Node::Param(start_id) {
                continue;
            }
            let mut values = goals
                .iter()
                .map(|t| format!(" \"{t}\""))
                .collect::<String>();
            let mut prove = TRY.to_string();
            if let Some(change) = change {
                let Change {
                    region,
                    at,
                    value,
                    size,
                    ..
                } = change;
                let after = self.flow.blocks[b].left.ok_or("missing vector memory")?;
                let text = self.flow.show(after, &plain);
                write!(values, " \"{text}\"").unwrap();
                let p = self.flow.params;
                self.flow.params += 1;
                let point = self.flow.term(Node::Param(p));
                let low = self.flow.term(Node::Param(start_id));
                let changed = BTreeMap::from([(own, point)]);
                let offset = self.flow.replace(at, &changed);
                let expected = self.flow.replace(value, &changed);
                let loaded = self.flow.term(Node::Load(after, region, offset, size));
                let claim = Claim {
                    bound: Some((p, low, args[index])),
                    guards: vec![],
                    goal: Fact(loaded, Cmp::Eq, expected),
                };
                let line = self.flow.blocks[h].line;
                self.flow.blocks[b]
                    .items
                    .push(Item::Need(line, Reason::Invariant, claim));
                let mut out = String::new();
                let mut labels = Vec::new();
                let mut mem = after;
                while let Node::Store(before, ..) = self.flow.node(mem) {
                    let label = format!("outside{}", labels.len());
                    let new = self.flow.show(mem, &plain);
                    let old = self.flow.show(before, &plain);
                    write!(out,"have {label} \"{new} cell = {old} cell\" {{ apply store_outside; {{ {{ left; arith }} | {{ right; arith }} | {{ left; diffs; arith }} | {{ right; diffs; arith }} }} }}; ").unwrap();
                    labels.push(label);
                    mem = before;
                }
                prove=format!("{{ assumption | arith | {{ diffs; arith }} | {{ intro; {out}rewrite [{}] }} | {TRY} }}",labels.join(", "));
            }
            let action = format!(
                "apply span_path{h} \"DIFF {stop} {start}\"{passed}{now}{values} >> {prove}"
            );
            self.behavior.step.insert((b, target), action);
            for &guard in guards {
                let p = self.flow.params;
                self.flow.params += 1;
                let point = self.flow.term(Node::Param(p));
                let low = self.flow.term(Node::Param(start_id));
                let goal = self
                    .flow
                    .replace_fact(guard, &BTreeMap::from([(own, point)]));
                let claim = Claim {
                    bound: Some((p, low, args[index])),
                    guards: Vec::new(),
                    goal,
                };
                let line = self.flow.blocks[h].line;
                self.flow.blocks[b]
                    .items
                    .push(Item::Need(line, Reason::Invariant, claim));
            }
        }
        Ok(())
    }
}
