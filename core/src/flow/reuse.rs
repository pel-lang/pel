use super::{inline, proof, turn, Goal, Part};
use crate::parse::{Expr, Function, Kernel, Lemma, Spec};
use std::cell::RefMut;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Arc;

#[derive(PartialEq)]
struct Mode {
    goal: Goal,
    kernel: Option<Kernel>,
    tight: bool,
    deep: bool,
    shaded: bool,
    stack: bool,
    fine: bool,
    vectors: bool,
    switches: Vec<String>,
    bare: BTreeSet<String>,
}

pub(super) struct Saved {
    source: Function,
    recheck: bool,
    previous: Option<BTreeSet<crate::arm::Reg>>,
    part: Option<Part>,
    original: Option<super::emit::Code>,
    pub summary: turn::Summary,
    pub chain: BTreeSet<usize>,
    pub woven: bool,
    pub facts: String,
}

impl Saved {
    fn exposes(
        &self,
        fresh: &Part,
        opened: &turn::Summary,
        chain: &BTreeSet<usize>,
        woven: bool,
    ) -> bool {
        let old = self.part.as_ref().expect("a saved image");
        old.spent == fresh.spent
            && old.code.depth == fresh.code.depth
            && old.code.inputs == fresh.code.inputs
            && old.code.left == fresh.code.left
            && old.code.touched == fresh.code.touched
            && self.summary == *opened
            && self.chain == *chain
            && self.woven == woven
    }

    pub(super) fn part(&mut self, borrow: bool) -> Part {
        if !borrow {
            return self.part.as_ref().expect("a saved helper").clone();
        }
        let part = self.part.take().expect("a saved helper");
        self.original = Some(part.code.clone());
        part
    }
}

#[derive(Default)]
pub struct Helpers {
    pub(super) stages: Option<Box<[super::build::Stage; 2]>>,
    specs: Vec<Arc<Spec>>,
    lemmas: Vec<Arc<Lemma>>,
    mode: Option<Mode>,
    separate: super::separate::Plan,
    saved: Vec<Option<Saved>>,
    callers: Vec<Vec<usize>>,
    reused: usize,
}

fn shared<T: PartialEq>(
    old: &mut Vec<Arc<T>>,
    main: &mut Function,
    field: impl Fn(&mut Function) -> &mut Vec<Arc<T>>,
) {
    let fresh = field(main).clone();
    for (current, saved) in field(main).iter_mut().zip(old.iter()) {
        if current == saved {
            current.clone_from(saved);
        }
    }
    old.clone_from(field(main));
    for helper in &mut main.helpers {
        for ((owned, source), shared) in field(helper).iter_mut().zip(&fresh).zip(old.iter()) {
            if Arc::ptr_eq(owned, source) {
                owned.clone_from(shared);
            }
        }
    }
}

fn previous(parts: &[Part]) -> BTreeSet<crate::arm::Reg> {
    let codes = parts.iter().map(|p| &p.code).collect::<Vec<_>>();
    super::emit::Code::again(&codes).touched
}

impl super::Numbers {
    const WORDS: usize = (u16::MAX as usize + 1) / u64::BITS as usize;

    pub(super) fn prior_constants(flow: &super::Flow) -> Arc<[u64]> {
        let mut earlier = vec![0u64; Self::WORDS];
        for &node in &flow.nodes {
            if let super::Node::Num(n) = node {
                if let Ok(n) = u16::try_from(n) {
                    earlier[usize::from(n / 64)] |= 1 << (n % 64);
                }
            }
        }
        earlier.into()
    }

    pub(super) fn for_helper(table: usize, earlier: Arc<[u64]>, declarations: usize) -> Self {
        Self {
            table,
            earlier,
            declarations,
            observed: (0..Self::WORDS).map(|_| AtomicU64::new(0)).collect(),
            budget: 0,
        }
    }

    fn uses_number(&self, n: usize) -> bool {
        self.observed
            .get(n / 64)
            .is_none_or(|word| word.load(Relaxed) & (1 << (n % 64)) != 0)
    }

    fn preserves_order(&self, old: &[super::Node], fresh: &[super::Node]) -> bool {
        let seen = |n: &super::Node| {
            let super::Node::Num(value) = *n else {
                return true;
            };
            let Ok(n) = u16::try_from(value) else {
                return true;
            };
            let word = usize::from(n / 64);
            let bit = 1 << (n % 64);
            self.earlier[word] & bit == 0
                && (matches!(n, 0 | 1) || self.observed[word].load(Relaxed) & bit != 0)
        };
        self.budget + fresh.len() <= 1 << 16
            && old
                .iter()
                .copied()
                .filter(seen)
                .eq(fresh.iter().copied().filter(seen))
    }
}

fn text_terms(spec: &Spec) -> Option<Vec<super::Node>> {
    let mut flow = super::Flow::default();
    flow.define(0, spec).ok()?;
    flow.specs[0].case_limit()?;
    flow.top(0).is_none().then_some(flow.nodes)
}

impl Helpers {
    fn refresh_texts(&mut self, f: &Function) {
        let Some(index) = f.specs.iter().position(|s| s.texts.is_some()) else {
            return;
        };
        let fresh = &f.specs[index];
        let Some(old) = self.specs.get(index) else {
            return;
        };
        let Some((before, after)) = old.texts.as_deref().zip(fresh.texts.as_deref()) else {
            return;
        };
        if before == after || fresh.name != old.name || fresh.line != old.line {
            return;
        }
        let Some(layout) = text_terms(old) else {
            return;
        };
        let Some(next) = text_terms(fresh) else {
            return;
        };
        let resized = before.len() != after.len();
        if !resized && layout != next {
            return;
        }
        for (saved, helper) in self.saved.iter_mut().zip(&f.helpers) {
            let Some(saved) = saved else { continue };
            let source = &mut saved.source;
            if !source.specs.get(index).is_some_and(|s| Arc::ptr_eq(s, old)) {
                continue;
            }
            let slot = source.tables.iter().position(|t| t.spec == index);
            let edited = slot.is_some()
                && (source.body != helper.body
                    || source.reads_changed_text(&old.name, before, after));
            if edited && !resized {
                continue;
            }
            if resized {
                let Some(numbers) = saved.part.as_ref().and_then(|p| p.flow.numbers.as_ref())
                else {
                    continue;
                };
                saved.recheck |= edited || !numbers.preserves_order(&layout, &next);
                if edited {
                    source.body.clone_from(&helper.body);
                }
                if let Some(slot) = slot {
                    saved.recheck |=
                        numbers.uses_number(before.len()) || numbers.uses_number(after.len());
                    let Some(buffer) = source
                        .signature
                        .buffers
                        .iter_mut()
                        .find(|b| b.name == old.name)
                    else {
                        continue;
                    };
                    let Some((_, _, high)) = source
                        .requires
                        .get_mut(slot)
                        .and_then(|(_, c)| c.range.as_mut())
                    else {
                        continue;
                    };
                    let count = after.len() as u64;
                    *high = Expr::Num(count);
                    source.tables[slot].count = count;
                    buffer.fixed = Some(count);
                    if let Some(part) = saved.part.as_mut().filter(|_| !saved.recheck) {
                        part.flow.fixed.insert(buffer.region.0, count);
                        for law in std::iter::once(&mut part.law).chain(&mut part.inner) {
                            let mut buffers = law.signature.buffers.iter_mut();
                            if let Some(b) = buffers.find(|b| b.name == old.name) {
                                b.fixed = Some(count);
                            }
                        }
                    }
                }
            }
            source.specs[index].clone_from(fresh);
        }
    }

    fn intern(&mut self, f: &mut Function) {
        if self.mode.as_ref().is_some_and(|m| m.goal == Goal::Image) {
            self.refresh_texts(f);
        }
        shared(&mut self.specs, f, |f| &mut f.specs);
        shared(&mut self.lemmas, f, |f| &mut f.lemmas);
    }

    pub fn metrics(&self) -> (usize, usize) {
        (self.reused, self.saved.len())
    }

    fn discard(&mut self, start: usize) {
        for entry in &mut self.saved[start..] {
            self.reused -= usize::from(entry.take().is_some_and(|s| !s.recheck));
        }
    }

    fn revisit(&mut self, callee: usize) {
        let Some(callers) = self.callers.get(callee) else {
            return self.discard(callee + 1);
        };
        for &caller in callers {
            if let Some(old) = &mut self.saved[caller] {
                self.reused -= usize::from(!old.recheck);
                old.recheck = true;
            }
        }
    }

    pub(super) fn before(
        &mut self,
        index: usize,
        parts: &[Part],
        opened: &[turn::Summary],
        chains: &[BTreeSet<usize>],
        woven: &BTreeSet<usize>,
    ) {
        if let Some(i) = index.checked_sub(1) {
            if let Some(saved) = self.saved[i].take_if(|s| s.recheck) {
                if !saved.exposes(&parts[i], &opened[i], &chains[i], woven.contains(&i)) {
                    self.revisit(i);
                }
            }
        }
        let prefix = self
            .saved
            .get(index)
            .and_then(Option::as_ref)
            .and_then(|s| s.previous.as_ref());
        if prefix.is_some_and(|old| *old != previous(parts)) {
            self.discard(index);
        }
    }

    pub(super) fn get(&mut self, index: usize) -> Option<&mut Saved> {
        self.saved
            .get_mut(index)?
            .as_mut()
            .filter(|s| !s.recheck && s.part.is_some())
    }

    pub(super) fn restore(&mut self, parts: Vec<Part>) {
        for (slot, mut part) in self.saved.iter_mut().zip(parts) {
            let Some(saved) = slot else { continue };
            if let Some(code) = saved.original.take() {
                part.code = code;
                part.calm = false;
                saved.part = Some(part);
            }
        }
    }

    pub(super) fn retain_helpers(
        &mut self,
        helpers: &[Function],
        parts: &[Part],
        opened: &[turn::Summary],
        chains: &[BTreeSet<usize>],
        woven: &BTreeSet<usize>,
        (facts, offsets): (&str, &[usize]),
    ) {
        let image = self.mode.as_ref().is_some_and(|m| m.goal == Goal::Image);
        for (i, slot) in self.saved.iter_mut().enumerate() {
            slot.get_or_insert_with(|| Saved {
                source: helpers[i].clone(),
                recheck: false,
                previous: (image && helpers[i].decreases.is_some()).then(|| previous(&parts[..i])),
                part: Some(parts[i].clone()),
                original: None,
                summary: opened[i].clone(),
                chain: chains[i].clone(),
                woven: woven.contains(&i),
                facts: facts[offsets[i]..offsets[i + 1]].to_string(),
            });
        }
    }
}

pub(super) fn start<'a>(
    probe: &'a proof::Probe,
    function: &mut Function,
    goal: Goal,
    (kernel, tight, deep, shaded): (Option<Kernel>, bool, bool, bool),
) -> Option<RefMut<'a, Helpers>> {
    let mut reuse = probe.reuse?.borrow_mut();
    let helpers = &function.helpers;
    if !matches!(goal, Goal::Image | Goal::Scalar | Goal::Feedback)
        || probe.grown.is_some()
        || !probe.typed.is_empty()
        || super::adopt::given().is_some()
        || helpers.iter().any(|f| f.team.is_some())
        || crate::heap::tight()
    {
        if let Some(edits) = &probe.memo.edits {
            edits.clear();
        }
        *reuse = Helpers::default();
        return None;
    }
    let mode = Mode {
        goal,
        kernel,
        tight,
        deep,
        shaded,
        stack: function.signature.stack.is_some(),
        fine: probe.fine,
        vectors: super::facts::Licence::Vectors.open(),
        switches: crate::switch::changed(),
        bare: probe.bare.borrow().clone(),
    };
    let changed = reuse.mode.as_ref() != Some(&mode);
    let declarations = !changed && reuse.specs == function.specs && reuse.lemmas == function.lemmas;
    if let Some(edits) = &probe.memo.edits {
        if !declarations {
            edits.clear();
        }
    }
    if changed {
        reuse.mode = Some(mode);
        reuse.stages = None;
        reuse.saved.clear();
    }
    reuse.intern(function);
    let helpers = &function.helpers;
    reuse.saved.resize_with(helpers.len(), || None);
    reuse.reused = 0;
    let compare = declarations && goal == Goal::Image;
    reuse.callers.clear();
    if compare {
        reuse.callers.resize_with(helpers.len(), Vec::new);
    }
    let mut valid = BTreeMap::<&String, usize>::new();
    let mut calls = Vec::new();
    for (i, helper) in helpers.iter().enumerate() {
        let same = probe.separate.same(&helper.name, &reuse.separate);
        let replacement = compare
            && (same
                || probe.separate.has_entry(&helper.name)
                    && reuse.separate.has_entry(&helper.name));
        let known = reuse.saved[i].as_mut().is_some_and(|saved| {
            if saved.part.is_none() {
                return false;
            }
            if same && saved.source == *helper {
                return true;
            }
            if replacement {
                let mut previous = helper.clone();
                previous.body.clone_from(&saved.source.body);
                saved.recheck = true;
                return saved.source == previous;
            }
            false
        });
        let recursive = helper.decreases.is_some();
        let compatible = goal == Goal::Image || !recursive || reuse.reused == i;
        if known && compatible {
            calls.clear();
            inline::called(&helper.body, &mut calls);
            let intact = calls.iter().all(|name| {
                let Some(&callee) = valid.get(name) else {
                    return recursive && name == &helper.name;
                };
                if compare {
                    reuse.callers[callee].push(i);
                }
                true
            });
            if compare || intact {
                let saved = reuse.saved[i].as_mut().expect("a known helper");
                saved.recheck |= !intact;
                valid.insert(&helper.name, i);
                reuse.reused += usize::from(!saved.recheck);
                continue;
            }
        }
        reuse.saved[i] = None;
    }
    reuse.separate = probe.separate.clone();
    Some(reuse)
}

#[cfg(test)]
mod tests {
    use super::super::{drive, proof, Flow, Goal, Node::Num, Numbers};
    use super::Helpers;
    use std::cell::RefCell;

    #[test]
    fn text_terms_preserve_observed_order_and_graph_budget() {
        let mut flow = Flow::default();
        flow.constant(11);
        let earlier = Numbers::prior_constants(&flow);
        let declaration = flow.constant(29);
        flow.numbers = Some(Numbers::for_helper(0, earlier, flow.nodes.len()));
        assert_eq!(flow.rebase(declaration, 0, None), declaration);
        assert_eq!(flow.interned(Num(31)), None);
        flow.implicit(Some(0), |f| f.constant(37));
        flow.constant(11);
        let numbers = flow.numbers.as_mut().unwrap();
        let old = [Num(11), Num(29), Num(31), Num(37)];
        let shifted = [Num(23), Num(29), Num(11), Num(31)];
        assert!(numbers.preserves_order(&old, &shifted));
        assert!(!numbers.preserves_order(&old, &[Num(31), Num(29)]));
        assert!(!numbers.preserves_order(&old, &[Num(29)]));
        numbers.budget = (1 << 16) - shifted.len() + 1;
        assert!(!numbers.preserves_order(&old, &shifted));
    }

    #[test]
    fn edits_rebuild_callers_and_keep_independent_functions() {
        let source = "
            fn one(x: usize) -> usize { return x + 1; }
            fn two(x: usize) -> usize { return one(x) + 2; }
            fn three(x: usize) -> usize { return x + 3; }
            pub fn read(x: usize) -> usize stack 128 {
                let a = two(x);
                return three(a);
            }
        ";
        let helpers = RefCell::new(Helpers::default());
        let run = |source: &str| {
            let src = crate::parse::module::select(source, "read", &[]).unwrap();
            let probe = proof::Probe {
                src: &src,
                separate: &Default::default(),
                typed: &Default::default(),
                limit: None,
                grown: None,
                purse: usize::MAX,
                fine: false,
                memo: &Default::default(),
                bare: &Default::default(),
                reuse: Some(&helpers),
            };
            let function = crate::parse::parse(&src).unwrap();
            let actual = drive::arranged(function, Goal::Image, (false, true), &probe).unwrap();
            let fresh = drive::compile(&src, Goal::Image).unwrap();
            assert_eq!(actual.image, fresh.image);
            assert_eq!(actual.facts, fresh.facts);
            assert_eq!(actual.listing, fresh.listing);
            helpers.borrow().metrics()
        };
        assert_eq!(run(source), (0, 3));
        assert_eq!(run(&source.replace("three(a)", "three(x)")), (3, 3));
        assert_eq!(run(&source.replace("x + 1", "x + 4")), (1, 3));
        assert_eq!(run(source), (1, 3));
        assert_eq!(run(&source.replace("x + 3", "x + 5")), (2, 3));
        assert_eq!(run(source), (2, 3));
        helpers.borrow_mut().saved[0].as_mut().unwrap().recheck = true;
        assert_eq!(run(source), (2, 3));
        let changes: [fn(&mut super::Part); 5] = [
            |p| p.code.depth.base += 16,
            |p| p.spent = !p.spent,
            |p| p.code.inputs = Some(Vec::new()),
            |p| {
                p.code.touched.insert(15);
            },
            |p| {
                p.code.left.insert(7, 15);
            },
        ];
        for change in changes {
            {
                let mut cache = helpers.borrow_mut();
                let first = cache.saved[0].as_mut().unwrap();
                first.recheck = true;
                change(first.part.as_mut().unwrap());
            }
            assert_eq!(run(source), (1, 3));
        }
    }
}
