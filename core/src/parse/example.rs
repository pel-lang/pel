use super::{constant, Claim, Condition, Expr, Function};
use crate::model::{Cmp, Given, Region};

impl Given {
    fn meets(&self, other: &Self) -> bool {
        self.slot == other.slot
            && match (self.bytes, other.bytes) {
                (Some((a, m)), Some((b, n))) => {
                    a < b.saturating_add(n.bytes()) && b < a.saturating_add(m.bytes())
                }
                _ => true,
            }
    }
}

impl Function {
    pub(crate) fn example(&self) -> Result<Vec<Given>, String> {
        let mut out = Vec::<Given>::new();
        for (line, c) in &self.example {
            let told = |e: &str| format!("line {line}: {e}");
            let own = self.given(c).map_err(|e| told(&e))?;
            if out.iter().any(|old| old.meets(&own)) {
                return Err(told("the example names this place twice"));
            }
            out.push(own);
        }
        for ((line, _), own) in self.example.iter().zip(&out) {
            let Some((at, size)) = own.bytes else {
                continue;
            };
            let region = Region(own.slot);
            let count = match self.signature.known(region) {
                Some(n) => n,
                None => {
                    let count = self.signature.size(region);
                    let found = out.iter().find(|g| g.slot == count.slot);
                    let found = count.value(found.map_or(0, |g| g.value));
                    found.unwrap_or(u64::MAX)
                }
            };
            let room = count.saturating_mul(self.signature.unit(region).stride);
            if at.checked_add(size.bytes()).is_none_or(|end| end > room) {
                return Err(format!(
                    "line {line}: the example names a place outside the slice"
                ));
            }
        }
        Ok(out)
    }

    fn given(&self, claim: &Claim) -> Result<Given, String> {
        let form = "an example gives numbers, such as 'n == 3', 'a.len() == 8' or 'a[2] == 1'";
        let Some(Condition(place, Cmp::Eq, value)) = claim.plain() else {
            return Err(form.into());
        };
        let value = constant::value(value).map_err(|_| form)?;
        let own = &self.signature;
        let buffer = |name: &str| own.buffer(name).ok_or(form);
        let (slot, bytes) = match place {
            Expr::Name(name) => {
                let scalar = own.scalars.iter().find(|s| s.name == *name);
                (scalar.ok_or(form)?.slot, None)
            }
            Expr::Length(name) => {
                let length = buffer(name)?.length();
                let known = "the length of this slice stands in its type already";
                (length.ok_or(known)?, None)
            }
            Expr::At(name, index, part) => {
                let found = buffer(name)?;
                let index = constant::value(index).map_err(|_| form)?;
                let (offset, size) = found.unit.part(*part)?;
                let at = index.checked_mul(found.unit.stride);
                let at = at.and_then(|n| n.checked_add(offset));
                if u128::from(value) >= size.limit() {
                    return Err("this value does not fit into its element".into());
                }
                (found.region.0, Some((at.ok_or(form)?, size)))
            }
            _ => return Err(form.into()),
        };
        Ok(Given { slot, bytes, value })
    }
}
