use super::*;
use crate::layout::Layout;

pub(super) fn share(id: usize, records: &mut [Record], template: &types::Product) -> Result<()> {
    let r = &records[id];
    let mut lanes = BTreeMap::<&Ty, Option<usize>>::new();
    let mut fields = vec![r.fields[0].clone()];
    let mut cases = r.cases.clone();
    for (_, slot) in &mut cases {
        let Some(index) = *slot else {
            continue;
        };
        let ty = r.fields[index].1;
        let key = &template.fields[index].1;
        let next = fields.len();
        if !ty.requires_place()
            && !matches!(
                key,
                Ty::Layer(Shell::View(_) | Shell::Edit | Shell::Borrow(_), _)
            )
        {
            let lane = match lanes.entry(key) {
                std::collections::btree_map::Entry::Occupied(e) => *e.get(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let layout = Layout::of(ty, records)?;
                    let separate = layout
                        .leaves
                        .iter()
                        .any(|leaf| matches!(leaf.ty, Type::View(..)));
                    *e.insert((!separate).then_some(next))
                }
            };
            if let Some(previous) = lane.filter(|i| *i < next) {
                if fields[previous].1 != ty {
                    return Err("different concrete types for one payload".into());
                }
                fields[previous].0 = format!("$payload{previous}");
                *slot = Some(previous);
                continue;
            }
        }
        *slot = Some(next);
        fields.push(r.fields[index].clone());
    }
    records[id].fields = fields;
    records[id].cases = cases;
    Ok(())
}
