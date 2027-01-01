use super::machine::Cc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Edit {
    Keep,
    Add(u8),
    SubFrom(u8),
    Multiply(u8),
    And(u8),
    Or(u8),
    Xor(u8),
    Set(u8),
}

impl Edit {
    fn apply(self, x: u8) -> u8 {
        match self {
            Self::Keep => x,
            Self::Add(k) => x.wrapping_add(k),
            Self::SubFrom(k) => k.wrapping_sub(x),
            Self::Multiply(k) => x.wrapping_mul(k),
            Self::And(k) => x & k,
            Self::Or(k) => x | k,
            Self::Xor(k) => x ^ k,
            Self::Set(k) => k,
        }
    }

    pub(super) fn constant(self) -> Option<u8> {
        match self {
            Self::Keep => None,
            Self::Set(k)
            | Self::Add(k)
            | Self::SubFrom(k)
            | Self::Multiply(k)
            | Self::And(k)
            | Self::Or(k)
            | Self::Xor(k) => Some(k),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Plan {
    pub comparison: Cc,
    pub key: u8,
    pub edits: [Edit; 2],
}

type Relation = [Option<u8>; 256];

fn selection(table: &Relation) -> Option<(Cc, u8)> {
    let n = table.iter().flatten().count();
    let first = table.iter().position(Option::is_some).unwrap_or(256);
    let last = table.iter().rposition(Option::is_some).unwrap_or(0);
    Some(match n {
        0 => (Cc::Lo, 0),
        256 => (Cc::Hs, 0),
        _ if last + 1 == n => (Cc::Ls, last as u8),
        _ if first + n == 256 => (Cc::Hs, first as u8),
        1 => (Cc::Eq, first as u8),
        255 => (Cc::Ne, table.iter().position(Option::is_none)? as u8),
        _ => return None,
    })
}

impl Plan {
    pub(super) fn filter(comparison: Cc, key: u8) -> Self {
        Self {
            comparison,
            key,
            edits: [Edit::Keep; 2],
        }
    }

    fn apply(self, x: u8) -> Option<u8> {
        self.comparison
            .test(x.into(), self.key.into())
            .then(|| self.edits[1].apply(self.edits[0].apply(x)))
    }

    fn matches(self, table: &Relation) -> bool {
        (0..=u8::MAX).all(|x| self.apply(x) == table[usize::from(x)])
    }

    pub(super) fn synthesize(table: &Relation) -> Option<Self> {
        let (comparison, key) = selection(table)?;
        let mut plan = Self::filter(comparison, key);
        if plan.matches(table) {
            return Some(plan);
        }
        let selected: Vec<_> = (0..=u8::MAX)
            .filter_map(|x| table[usize::from(x)].map(|y| (x, y)))
            .collect();
        let &(a, b) = selected.first()?;
        let mask = selected.iter().fold(0, |m, &(_, y)| m | y);
        let bits = selected.iter().fold(255, |m, &(_, y)| m & y);
        let finish = |x: u8| {
            [
                Edit::Add(b.wrapping_sub(x)),
                Edit::Xor(b ^ x),
                Edit::And(mask),
                Edit::Or(bits),
                Edit::SubFrom(b.wrapping_add(x)),
            ]
        };
        let fits = |left: Edit, right: Edit| {
            selected
                .iter()
                .all(|&(x, y)| right.apply(left.apply(x)) == y)
        };
        let mut single = finish(a)
            .into_iter()
            .chain([Edit::Set(b)])
            .chain((2..=u8::MAX).map(Edit::Multiply));
        if let Some(op) = single.find(|&s| fits(s, Edit::Keep)) {
            plan.edits[0] = op;
        } else {
            let mut first = (0..=u8::MAX).flat_map(|k| {
                [
                    Edit::Add(k),
                    Edit::Xor(k),
                    Edit::And(k),
                    Edit::Or(k),
                    Edit::SubFrom(k),
                    Edit::Multiply(k),
                ]
            });
            plan.edits = first.find_map(|left| {
                finish(left.apply(a))
                    .into_iter()
                    .find(|&right| fits(left, right))
                    .map(|right| [left, right])
            })?;
        }
        plan.matches(table).then_some(plan)
    }
}
