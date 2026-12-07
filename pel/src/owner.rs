use crate::lower::Signature;

#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) struct Owner {
    pub(crate) n: usize,
    pub(crate) w: usize,
}

impl Owner {
    pub(crate) fn of(n: usize, wide: bool) -> Owner {
        Owner { n, w: if wide { 8 } else { 1 } }
    }

    pub(crate) fn wide(&self) -> bool {
        self.w == 8
    }

    pub(crate) fn ext(&self, r: &str) -> String {
        match self.wide() {
            true => format!("8 * {r} {}", self.n + 1),
            false => format!("{r} {}", self.n + 1),
        }
    }

    pub(crate) fn at(&self, r: &str, h: &str, i: &str) -> String {
        match self.wide() {
            true => format!("load 8 {h} ({r} {} + 8 * {i})", self.n),
            false => format!("{h} ({r} {} + {i})", self.n),
        }
    }

    pub(crate) fn range(&self, r: &str, p: &str) -> String {
        format!("({r} {n} <= {p} /\\ {p} < {r} {n} + {})", self.ext(r), n = self.n)
    }

    pub(crate) fn view(&self, h: &str) -> String {
        format!("(sq_of (r {}) (\\i. {}))", self.n + 1, self.at("r", h, "i"))
    }
}

pub(crate) fn owners(g: &Signature) -> Vec<Owner> {
    g.unique.iter().map(|n| Owner::of(*n, g.wide.contains(n))).collect()
}

pub(crate) fn mixed(list: &[Owner]) -> bool {
    list.iter().any(|o| o.wide())
}

pub(crate) fn spans(list: &[Owner], r: &str) -> String {
    list.iter().rev().fold("Open".to_string(), |w, o| format!("(Span ({r} {}) ({}) {w})", o.n, o.ext(r)))
}

pub(crate) fn ranges(list: &[Owner], r: &str, p: &str) -> String {
    list.iter().map(|o| o.range(r, p)).collect::<Vec<_>>().join(" \\/ ")
}
