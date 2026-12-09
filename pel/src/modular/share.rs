use super::{Layout, Node};
use crate::Res;
use std::cell::RefCell;

thread_local! {
    static LAID: RefCell<Vec<(String, String, String, usize)>> = const { RefCell::new(vec![]) };
    static USED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) fn is(node: &Node) -> bool {
    node.module.starts_with(['^', '>'])
}

fn plain(node: &Node) -> bool {
    !node.cyc && !node.ev && node.conv.is_none()
}

fn mark(node: &mut Node, seen: &mut Vec<String>) {
    seen.push(node.module.clone());
    let keep = plain(node);
    for k in node.kids.iter_mut() {
        if keep && plain(k) && seen.contains(&k.module) && !k.kids.iter().any(|g| g.cyc) {
            USED.with(|u| u.set(true));
            k.module = format!("^{}", k.module);
            k.kids.clear();
            k.deep = 0;
        } else {
            mark(k, seen);
        }
    }
}

pub(super) fn dedup(mut root: Node) -> Node {
    LAID.with(|l| l.borrow_mut().clear());
    USED.with(|u| u.set(false));
    if std::env::var("PEL_SHARE").as_deref() != Ok("0") {
        mark(&mut root, &mut vec![]);
    }
    root
}

pub(super) fn used() -> bool {
    USED.with(|u| u.get())
}

pub(super) fn defs() -> &'static str {
    match used() {
        true => "define pel_far = 4;\n\n",
        false => "",
    }
}

pub(super) fn fact() -> &'static str {
    match used() {
        true => "  have far \"pel_far = 4\" { simp [pel_far_def] }\n",
        false => "",
    }
}

pub(super) fn laid(node: &Node, at: &str, got: &(String, usize)) {
    LAID.with(|l| l.borrow_mut().push((node.module.clone(), at.to_string(), got.0.clone(), got.1)));
}

pub(super) fn lay(lay: &mut Layout, node: &Node) -> Res<(String, usize)> {
    if node.module.starts_with('>') {
        return super::flat::far(lay, node);
    }
    let name = node.module.trim_start_matches('^').to_string();
    let (_, target, d, need) = LAID
        .with(|l| l.borrow().iter().find(|x| x.0 == name).cloned())
        .ok_or_else(|| format!("{name} is used before it is laid out"))?;
    let here = lay.pos.clone();
    let span = here
        .strip_prefix(&target)
        .and_then(|s| s.strip_prefix(" + "))
        .ok_or_else(|| format!("{name} is not laid out before its second use"))?
        .to_string();
    let mut sizes: Vec<&str> = span.split(" + ").filter(|t| t.ends_with("_size")).collect();
    sizes.sort();
    sizes.dedup();
    let size_defs: String = sizes.iter().map(|s| format!("{s}_def, ")).collect();
    let n = lay.backs.len();
    let back = format!("{}_b{n}", lay.label);
    lay.backs.push(back.clone());
    lay.defs += &format!(
        "evaluate {back}_code {back}_made = Cons (Branch (BACK ({span}))) Nil [{size_defs}back_diff, WORD_def];\n\n\
         compute {back} = assemble {back}_code [{back}_code_def, split_word_def];\n\n\
         theorem {back}_len: blen {back} = 4\nproof simp [{back}_def] qed\n\n\
         theorem {back}_installed: !mem p. aligned p /\\ loaded {back} mem p ==> \
         installed (Cons (Branch (BACK ({span}))) Nil) (fetch mem) p\nproof\n  rewrite [{back}_made]\n  \
         unfold [{back}_def, {back}_code_def]\n  repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
        crate::lower::DECODE
    );
    let code = lay.code.clone();
    let stub = lay.put(back.clone(), "4");
    let s = &node.spec;
    let (w, z) = (format!("pel_{s}_writes"), format!("pel_{s}_spec"));
    lay.proof += &format!(
        "  have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\"\n    \
         {{ apply installed_within {{ apply {back}_installed >> assumption }} {{ arith }} {{ simp; arith }} }}\n  \
         have \"aligned ({stub} + 4)\" {{ apply aligned_next; assumption }}\n  \
         have sh{n} \"{stub} = {target} + ({span})\" {{ arith }}\n  \
         have \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({target} + ({span}))\"\n    \
         {{ have t \"installed (Cons (Branch (BACK ({span}))) Nil) {code} ({stub})\" {{ assumption }}; unfold_at t [sh{n}]; assumption }}\n  \
         have \"meets {code} ({target}) ({d}) {w} {z}\" {{ apply low2; assumption }}\n  \
         have \"meets {code} ({target} + ({span})) ({d}) {w} {z}\" {{ apply stub_back >> {{ assumption | arith }} }}\n  \
         have \"meets2 (arm {code}) arm_std ({d}) {w} quiet (lift_z {z}) ({stub})\"\n    \
         {{ {{ rewrite [sh{n}]; apply lift2; assumption }} | {{ apply lift2; apply low2; apply lift2; simp_all [sh{n}]; assumption }} }}\n"
    );
    Ok((d, need))
}
