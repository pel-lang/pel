use super::{image_of, Layout, Node};
use crate::Res;
use std::cell::RefCell;
use std::collections::HashMap;

struct Kid {
    name: String,
    var: String,
    need: usize,
    span: usize,
}

thread_local! {
    static SIZES: RefCell<HashMap<String, usize>> = RefCell::new(HashMap::new());
    static KIDS: RefCell<Vec<Kid>> = const { RefCell::new(vec![]) };
    static FARS: RefCell<(String, Vec<usize>)> = const { RefCell::new((String::new(), vec![])) };
}

pub(crate) fn measure(out: &std::path::Path, names: &[String]) {
    let mut map = HashMap::new();
    for n in names {
        let Ok(text) = std::fs::read_to_string(out.join(format!("{n}_code.thy"))) else { continue };
        if !text.contains(&format!("compute pel_{n}_machine = assemble pel_{n}_code ")) {
            continue;
        }
        let head = format!("define pel_{n}_code = ");
        let Some(line) = text.lines().find(|l| l.starts_with(&head)) else { continue };
        map.insert(format!("pel_{n}"), 4 * line.matches("Cons ").count());
    }
    SIZES.with(|s| *s.borrow_mut() = map);
}

fn size_of(module: &str) -> Option<usize> {
    SIZES.with(|s| s.borrow().get(module).copied())
}

pub(super) fn enabled() -> bool {
    std::env::var("PEL_FLAT").as_deref() != Ok("0")
}

pub(super) fn measured(name: &str) -> bool {
    size_of(&format!("pel_{name}")).is_some()
}

fn fits(node: &Node) -> bool {
    !node.cyc && !node.ev && node.conv.is_none() && size_of(&node.module).is_some() && node.kids.iter().all(fits)
}

fn offset(pos: &str) -> Res<usize> {
    let mut n = 0;
    for t in pos.split(" + ").skip(1) {
        n += match t.trim_matches(['(', ')']) {
            "pel_far" => 4,
            t => match t.strip_suffix("_size") {
                Some(m) => size_of(m).ok_or_else(|| format!("link: the size of {m} is not known"))?,
                None => t.parse::<usize>().map_err(|_| format!("link: {t} in a position"))?,
            },
        };
    }
    Ok(n)
}

pub(super) fn far(lay: &mut Layout, node: &Node) -> Res<(String, usize)> {
    let name = node.module.trim_start_matches('>').to_string();
    let here = offset(&lay.pos)?;
    let (var, d, need, span) = KIDS
        .with(|k| k.borrow().iter().find(|x| x.name == name).map(|x| (x.var.clone(), x.need.to_string(), x.need, x.span)))
        .ok_or_else(|| format!("link: {name} has no place"))?;
    let k = span.checked_sub(here).ok_or_else(|| format!("link: {name} lies before its caller"))?;
    let (root, fresh) = FARS.with(|f| {
        let mut f = f.borrow_mut();
        let fresh = !f.1.contains(&k);
        if fresh {
            f.1.push(k);
        }
        (f.0.clone(), fresh)
    });
    let stub = format!("{root}_far{k}");
    lay.backs.push(stub.clone());
    if fresh {
        lay.defs += &format!(
        "define {stub}_code = Cons (Branch {k}) Nil;\n\n\
         compute {stub} = assemble {stub}_code [{stub}_code_def, split_word_def];\n\n\
         theorem {stub}_len: blen {stub} = 4\nproof simp [{stub}_def] qed\n\n\
         theorem {stub}_installed: !mem p. aligned p /\\ loaded {stub} mem p ==> \
         installed (Cons (Branch {k}) Nil) (fetch mem) p\nproof\n  \
         unfold [{stub}_def, {stub}_code_def]\n  repeat {{\n    {}\n  }}\n  intro; apply load_nil >> assumption\nqed\n\n",
            crate::lower::DECODE
        );
    }
    let code = lay.code.clone();
    let at = lay.put(stub.clone(), "4");
    let s = &node.spec;
    lay.proof += &format!(
        "  have \"installed (Cons (Branch {k}) Nil) {code} ({at})\"\n    \
         {{ apply installed_within {{ apply {stub}_installed >> assumption }} {{ arith }} {{ simp; arith }} }}\n  \
         have \"aligned ({at} + 4)\" {{ apply aligned_next; assumption }}\n  \
         have \"meets2 (arm {code}) arm_std ({d}) pel_{s}_writes quiet (lift_z pel_{s}_spec) ({at})\"\n    \
         {{ apply pel_far2 \"{code}\" \"{at}\" \"{k}\" >> {{ assumption | arith | {{ have e \"{var} = {at} + {k}\" {{ arith }}; have t \"meets2 (arm {code}) arm_std ({d}) pel_{s}_writes quiet (lift_z pel_{s}_spec) {var}\" {{ assumption }}; unfold_at t [e]; assumption }} }} }}\n"
    );
    Ok((d, need))
}

struct Block {
    name: String,
    spec: String,
    kids: Vec<String>,
    size: usize,
    pos: usize,
    need: usize,
}

fn image(names: impl DoubleEndedIterator<Item = String>) -> String {
    let mut names = names.rev();
    let last = names.next().expect("a linked image needs a block");
    names.fold(format!("{last}_image"), |tail, name| format!("(join {name}_image {tail})"))
}

fn place(pos: usize) -> String {
    match pos {
        0 => "p".to_string(),
        n => format!("p + {n}"),
    }
}

fn claim(block: &Block, lo: &str, hi: &str, origin: usize) -> String {
    format!(
        "meets2 (arm (within {lo} {hi} (fetch h))) arm_std ({}) pel_{s}_writes quiet (lift_z pel_{s}_spec) ({})",
        block.need, place(block.pos - origin), s = block.spec,
    )
}

struct Placement<'a> {
    label: &'a str,
    blocks: &'a [Block],
    index: HashMap<&'a str, usize>,
}

impl<'a> Placement<'a> {
    fn new(label: &'a str, blocks: &'a [Block]) -> Self {
        let index = blocks.iter().enumerate().map(|(i, b)| (b.name.as_str(), i)).collect();
        Self { label, blocks, index }
    }

    fn proof(&self, range: std::ops::Range<usize>, lo: &str, hi: &str, origin: usize) -> String {
        let mut proof = String::new();
        for b in &self.blocks[range.clone()] {
            let pos = b.pos - origin;
            if pos > 0 {
                proof += &format!(
                    "  have \"aligned (p + {pos})\" {{ apply pel_al4 \"p\" \"{}\" >> {{ assumption | arith }} }}\n",
                    pos / 4,
                );
            }
        }
        for i in range.rev() {
            let b = &self.blocks[i];
            let args: String = b.kids.iter()
                .map(|k| format!(" \"{}\"", place(self.blocks[self.index[k.as_str()]].pos - origin)))
                .collect();
            let name = format!("{}_g{i}", self.label);
            proof += &format!(
                "  have \"{}\"\n    \
                 {{ apply {name}_link \"h\" \"{lo}\" \"{hi}\" \"{}\"{args} >> {{ assumption | arith | {{ unfold [{name}_n_def]; arith }} }} }}\n",
                claim(b, lo, hi, origin), place(b.pos - origin),
            );
        }
        proof
    }

    fn grouped(&self, width: usize, parts: &mut Batches) -> String {
        use std::collections::BTreeSet;
        let mut imports = vec![BTreeSet::new(); parts.groups.len()];
        let mut exports = imports.clone();
        exports[0].insert(0);
        for (i, block) in self.blocks.iter().enumerate() {
            for k in &block.kids {
                let j = self.index[k.as_str()];
                if i / width != j / width {
                    imports[i / width].insert(j);
                    exports[j / width].insert(j);
                }
            }
        }
        let label = self.label;
        let upper = format!("(p + {label}_size)");
        let mut proof = String::new();
        for (g, section) in parts.groups.iter_mut().enumerate().rev() {
            let range = g * width..self.blocks.len().min((g + 1) * width);
            let origin = self.blocks[range.start].pos;
            let last = &self.blocks[range.end - 1];
            let end = imports[g].iter().map(|&j| self.blocks[j].pos).fold(last.pos + last.size, usize::max) - origin;
            let group = format!("{label}_part{g}");
            let image = image(range.clone().map(|i| format!("{label}_g{i}")));
            let lens: String = range.clone().map(|i| format!("{label}_g{i}_len, {label}_g{i}_n_def, ")).collect();
            let bytes = last.pos + last.size - origin;
            section.text += &format!(
                "define {group}_image = {image};\n\n\
                 theorem {group}_len: blen {group}_image = {bytes}\nproof\n  \
                 simp [{group}_image_def, {lens}pel_blen_join]\nqed\n\n"
            );
            let mut conditions = format!("aligned p /\\ lo <= p /\\ p + {end} <= hi /\\ hi < WORD /\\\n  loaded {group}_image h p");
            for &j in &imports[g] {
                conditions += &format!(" /\\\n  {}", claim(&self.blocks[j], "lo", "hi", origin));
            }
            let result = |lo: &str, hi: &str, at| exports[g].iter()
                .map(|&j| claim(&self.blocks[j], lo, hi, at))
                .collect::<Vec<_>>().join(" /\\ ");
            section.text += &format!(
                "theorem {label}_placed{g}: !h lo p hi. {conditions} ==>\n  {}\nproof\n  intro\n  \
                 have block \"loaded {group}_image h p\" {{ assumption }}\n  \
                 simp_at block [{group}_image_def, loaded_join, {lens}arith_assoc]\n{}  conjs >> assumption\nqed\n\n",
                result("lo", "hi", origin), self.proof(range, "lo", "hi", origin),
            );
            let base = place(origin);
            if origin != 0 {
                proof += &format!("  have \"aligned ({base})\" {{ apply pel_al4 \"p\" \"{}\" >> {{ assumption | arith }} }}\n", origin / 4);
            }
            proof += &format!(
                "  have sector{g} \"{}\"\n    {{ note call {label}_placed{g} \"h\" \"p\" \"{base}\" \"p + {label}_size\"\n      \
                 unfold_last [arith_assoc]\n      apply call >> {{ assumption | arith }} }}\n",
                result("p", &upper, 0),
            );
            if exports[g].len() > 1 {
                proof += &format!("  cases sector{g}\n");
            }
        }
        proof
    }
}

fn collect<'a>(node: &'a Node, seen: &mut Vec<&'a Node>, order: &mut Vec<&'a Node>) {
    if seen.iter().any(|n| n.module == node.module) {
        return;
    }
    seen.push(node);
    for k in &node.kids {
        collect(k, seen, order);
    }
    order.push(node);
}

const HELP: &str = "define pel_far = 4;\n\n\
theorem pel_blen_join: !x y. blen (join x y) = blen x + blen y\nproof\n  apply bytes_induct\n  \
{ intro; simp [join_def, blen_def] }\n  { intro; rewrite [join_def, blen_def, h1]; arith }\nqed\n\n\
theorem pel_far2: !f q k n M Z. installed (Cons (Branch k) Nil) f q /\\ q + k < WORD /\\\n  \
meets2 (arm f) arm_std n M quiet (lift_z Z) (q + k) ==> meets2 (arm f) arm_std n M quiet (lift_z Z) q\nproof\n  \
intro; unfold_at h1 [installed_def]\n  apply lift2; apply stub_meets \"f\" \"q\" \"k\" \"q + k\"\n  \
{ assumption }\n  { apply wadd_small { simp } { assumption } }\n  { apply low2; assumption }\nqed\n\n\
theorem pel_al4: !p n q. aligned p /\\ p + 4 * n = q ==> aligned q\nproof\n  \
intro; unfold_at h1 [aligned_def]\n  unfold [aligned_def]; exists \"k + n\"; arith\nqed\n\n";

#[derive(Default)]
pub(crate) struct Batch {
    pub text: String,
    pub functions: Vec<String>,
}

pub(crate) struct Batches {
    pub support: String,
    pub groups: Vec<Batch>,
}

pub(super) struct Flat {
    pub batches: Option<Batches>,
    pub text: String,
    pub proof: String,
    pub depth: String,
    pub need: usize,
}

pub(super) fn link(root: &Node, label: &str, plain: bool, split: bool) -> Res<Option<Flat>> {
    if !plain || !enabled() || !fits(root) {
        return Ok(None);
    }
    let (mut seen, mut post) = (vec![], vec![]);
    collect(root, &mut seen, &mut post);
    let mut blocks: Vec<Block> = vec![];
    for node in post.iter().rev() {
        let (m, n) = (size_of(&node.module).unwrap_or(0), node.kids.len());
        let size = match (node.deep > 0, n) {
            (true, _) => m + 16 * n + 4,
            (false, 0) => m,
            (false, 1) => m + 8,
            (false, _) => m + 16 * (n - 1) + 4,
        };
        let pos = blocks.last().map_or(0, |b| b.pos + b.size);
        blocks.push(Block {
            name: node.module.clone(),
            spec: node.spec.clone(),
            kids: node.kids.iter().map(|k| k.module.clone()).collect(),
            size,
            pos,
            need: 0,
        });
    }
    let total = blocks.last().map_or(0, |b| b.pos + b.size);
    let code = "(within lo hi (fetch h))";
    let width = std::env::var("PEL_LINK_GROUP").ok().and_then(|n| n.parse::<usize>().ok()).unwrap_or(32);
    let mut batches = (split && width > 0 && post.len() >= width.saturating_mul(2)).then(|| Batches {
        support: HELP.to_string(),
        groups: (0..post.len().div_ceil(width)).map(|_| Batch::default()).collect(),
    });
    let mut text = if batches.is_some() { String::new() } else { HELP.to_string() };
    let (mut machines, mut pieces, mut lens) = (String::new(), String::new(), String::new());
    let segmented = batches.is_some() && std::env::var("PEL_LINK_IMAGE").as_deref() != Ok("flat");
    let mut selectors = std::collections::BTreeMap::new();
    FARS.with(|f| *f.borrow_mut() = (label.to_string(), vec![]));
    for node in &post {
        let at = blocks.iter().position(|b| b.name == node.module).ok_or("link: a function has no block")?;
        let mut kids = vec![];
        for (i, k) in blocks[at].kids.iter().enumerate() {
            let kid = blocks.iter().find(|b| b.name == *k).ok_or("link: a callee has no block")?;
            let span = kid.pos.checked_sub(blocks[at].pos).ok_or("link: a callee lies before its caller")?;
            kids.push(Kid { name: k.clone(), var: format!("t{i}"), need: kid.need, span });
        }
        let hyps: String = kids
            .iter()
            .zip(&node.kids)
            .map(|(k, n)| {
                format!(
                    " /\\\n  a + {} = {v} /\\ {v} <= hi /\\ meets2 (arm {code}) arm_std ({}) pel_{s}_writes quiet (lift_z pel_{s}_spec) {v}",
                    k.span,
                    k.need,
                    v = k.var,
                    s = n.spec
                )
            })
            .collect();
        let vars: String = kids.iter().map(|k| format!(" {}", k.var)).collect();
        KIDS.with(|x| *x.borrow_mut() = kids);
        let mut shell = (*node).clone();
        for k in shell.kids.iter_mut() {
            k.module = format!(">{}", k.module);
            k.kids.clear();
            k.deep = 0;
        }
        let bl = format!("{label}_g{at}");
        let mut lay = Layout {
            label: bl.clone(),
            code: code.into(),
            items: vec![],
            pos: "a".into(),
            defs: String::new(),
            proof: String::new(),
            modules: vec![],
            sels: 0,
            backs: vec![],
            depth: 0,
        };
        let (depth, need) = lay.lay(&shell)?;
        if offset(&lay.pos)? != blocks[at].size {
            return Err(format!("link: the block of {} has an unexpected size", node.spec));
        }
        let extended = node.extended_selector();
        let sel_done = selectors.contains_key(&extended);
        let sel = selectors.get(&extended).cloned().unwrap_or_else(|| {
            if selectors.is_empty() { format!("{label}_sel") } else { format!("{label}_sel{}", if extended { 8 } else { 7 }) }
        });
        let mut defs = String::new();
        for item in lay.defs.split("\n\n").filter(|i| !i.trim().is_empty()) {
            let own = [format!("define {bl}_c"), format!("compute {bl}_s"), format!("theorem {bl}_s")].iter().any(|h| item.starts_with(h.as_str()));
            if own && (lay.sels == 0 || sel_done || !(item.contains(&format!("{bl}_c0")) || item.contains(&format!("{bl}_s0")))) {
                continue;
            }
            defs += item;
            defs += "\n\n";
        }
        if lay.sels > 0 {
            selectors.insert(extended, sel.clone());
        }
        let rename = |t: &str| -> String {
            let mut out = String::new();
            let mut rest = t;
            let key = format!("{bl}_");
            while let Some(i) = rest.find(&key) {
                out += &rest[..i];
                let tail = &rest[i + key.len()..];
                let digits = tail[1.min(tail.len())..].chars().take_while(|c| c.is_ascii_digit()).count();
                match tail.chars().next() {
                    Some(c @ ('c' | 's')) if digits > 0 => {
                        out += &format!("{sel}{c}");
                        rest = &tail[1 + digits..];
                    }
                    _ => {
                        out += &key;
                        rest = tail;
                    }
                }
            }
            out + rest
        };
        lay.defs = rename(&defs);
        lay.proof = rename(&lay.proof);
        for item in lay.items.iter_mut() {
            item.0 = rename(&item.0);
        }
        let (image, machine_defs, size_list, sel_defs, rest) = image_of(&lay, &bl);
        let (sel_defs, rest) = (rename(&sel_defs), rename(&rest));
        let (bytes, sum) = rest.split_once('\u{1}').unwrap_or_default();
        let m = &node.module;
        let s = &node.spec;
        let dest = if let Some(parts) = batches.as_mut() {
            let section = &mut parts.groups[at / width];
            section.functions.push(s.clone());
            let prefix = format!("{bl}_");
            for item in lay.defs.split("\n\n").filter(|item| !item.trim().is_empty()) {
                let local = item.split_whitespace().nth(1).is_some_and(|name| name.starts_with(&prefix));
                let output = if local { &mut section.text } else { &mut parts.support };
                output.push_str(item);
                output.push_str("\n\n");
            }
            &mut section.text
        } else {
            text += &lay.defs;
            &mut text
        };
        *dest += &format!(
            "define {bl}_image = {image};\n\ndefine {bl}_n = {size};\n\n\
             theorem {bl}_len: blen {bl}_image = {bl}_n\nproof\n  \
             simp [{bl}_image_def, {bl}_n_def, pel_blen_join, {bytes}stub_size, {size_list}pel_far_def]\nqed\n\n\
             theorem {bl}_link: !h lo hi a{vars}. aligned a /\\ loaded {bl}_image h a /\\ lo <= a /\\ a + {bl}_n <= hi /\\ hi < WORD{hyps} ==>\n  \
             meets2 (arm {code}) arm_std ({need}) pel_{s}_writes quiet (lift_z pel_{s}_spec) a\nproof\n  intro\n  \
             have total \"{bl}_n = {sum}\" {{ simp [{bl}_n_def, {size_list}pel_far_def] }}\n  \
             have far \"pel_far = 4\" {{ simp [pel_far_def] }}\n  \
             have sz \"{m}_size = {msize}\" {{ simp [{m}_size_def] }}\n  \
             have tame \"!x. tame ({code} x)\" {{ apply tame_within; intro; apply tame_fetch }}\n  \
             have four \"size (Cons (Branch 4) Nil) = 4\" {{ simp }}\n  \
             have all \"loaded {bl}_image h a\" {{ assumption }}\n  \
             unfold_at all [{bl}_image_def, loaded_join, {bytes}stub_size]\n{}  \
             have last \"meets2 (arm {code}) arm_std ({depth}) pel_{s}_writes quiet (lift_z pel_{s}_spec) (a)\" {{ assumption }}\n  \
             {{ assumption | {{ have dd \"{depth} = {need}\" {{ simp }}; unfold_at last [dd]; assumption }} }}\nqed\n\n",
            lay.proof,
            size = blocks[at].size,
            msize = size_of(m).unwrap_or(0),
        );
        pieces += &format!("{bl}_image_def, ");
        if !segmented {
            machines += &machine_defs;
            pieces += &sel_defs;
        }
        lens += &format!("{bl}_len, {bl}_n_def, ");
        blocks[at].need = need;
    }
    let image = if let Some(parts) = &batches {
        let groups = (0..parts.groups.len()).map(|i| format!("{label}_part{i}"));
        lens.clear();
        for g in groups.clone() {
            pieces += &format!("{g}_image_def, ");
            lens += &format!("{g}_len, ");
        }
        image(groups)
    } else {
        image((0..blocks.len()).map(|i| format!("{label}_g{i}")))
    };
    text += &format!(
        "define {label}_image = {image};\n\n\
         evaluate {label}_machine {label}_made = {label}_image [{label}_image_def, {pieces}{machines}stub_def, split_word_def];\n\n\
         define {label}_size = {total};\n\n\
         theorem {label}_sized: blen {label}_machine = {label}_size\nproof\n  \
         have image \"{label}_machine = {label}_image\" {{ rewrite [{label}_made]; simp }}\n  \
         simp [image, {label}_image_def, pel_blen_join, {lens}{label}_size_def]\nqed\n\n"
    );
    let mut proof = format!(
        "  have total \"{label}_size = {total}\" {{ simp [{label}_size_def] }}\n  \
         have all \"loaded {label}_image h p\" {{ rewrite [{label}_made]; assumption }}\n  \
         simp_at all [{label}_image_def, loaded_join, {lens}arith_assoc]\n"
    );
    let layout = Placement::new(label, &blocks);
    proof += &match &mut batches {
        Some(parts) => layout.grouped(width, parts),
        None => layout.proof(0..blocks.len(), "p", &format!("(p + {label}_size)"), 0),
    };
    Ok(Some(Flat { batches, text, proof, depth: blocks[0].need.to_string(), need: blocks[0].need }))
}
