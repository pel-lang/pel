use super::*;
use std::sync::Arc;

pub(crate) struct Instances {
    affine: Vec<bool>,
    indices: BTreeMap<String, usize>,
    queue: Vec<Arc<Signature>>,
}

fn same_native(first: &Function, other: &Function) -> bool {
    let (
        Specification::Host { abi, args, .. },
        Specification::Host {
            abi: other_abi,
            args: other_args,
            ..
        },
    ) = (&first.specification, &other.specification)
    else {
        return false;
    };
    abi.native().is_some()
        && abi == other_abi
        && args == other_args
        && first.result == other.result
        && first.effects == other.effects
        && first
            .inputs
            .iter()
            .map(|(_, ty)| ty)
            .eq(other.inputs.iter().map(|(_, ty)| ty))
}

impl Instances {
    pub(super) fn new(source: &crate::specialize::Concrete, affine: Vec<bool>) -> Result<Self> {
        let mut indices = BTreeMap::new();
        let mut queue = Vec::new();
        let mut linked = BTreeMap::new();
        for (id, f) in source.functions.iter().enumerate() {
            let symbol = match &f.specification {
                Specification::Host { symbol, .. } => Some(symbol),
                Specification::Imported(_) => Some(&f.name),
                _ if f.public => Some(&f.name),
                _ => None,
            };
            if let Some(symbol) = symbol {
                if linked
                    .insert(symbol, f)
                    .is_some_and(|first| !same_native(first, f))
                {
                    return Err(format!(
                        "line {}: conflicting linked symbol '{symbol}'",
                        f.line
                    ));
                }
            }
            if indices.insert(f.name.clone(), id).is_some() {
                return Err(format!(
                    "line {}: duplicate function instance '{}'",
                    f.line, f.name
                ));
            }
            queue.push(Arc::new(Self::layout(f, &source.records)?));
        }
        for (f, sig) in source.functions.iter().zip(&queue) {
            let Some(name) = &sig.cleanup else {
                continue;
            };
            let invalid = || {
                format!(
                "line {}: expected a scoped acquisition with a fallible record result and a compatible finalizer", f.line
            )
            };
            let ResultType::Fallible(Type::Record(id, Mode::Owned)) = sig.result else {
                return Err(invalid());
            };
            if !source.records[id].affine {
                return Err(format!(
                    "line {}: declare the resource '{}' as an affine struct for scoped cleanup",
                    f.line, source.records[id].name
                ));
            }
            let finalizer = &source.functions[*indices.get(name).ok_or_else(invalid)?];
            let resource = Type::Record(id, Mode::Unique);
            let compatible = match finalizer.inputs.as_slice() {
                [(_, ty)] => *ty == resource,
                [(_, context @ Type::Record(_, Mode::Unique)), (_, ty)] => {
                    *ty == resource && f.inputs.first().is_some_and(|(_, t)| t == context)
                }
                _ => false,
            };
            if finalizer.cleanup.is_some()
                || finalizer.effects > f.effects
                || finalizer.result != ResultType::Status
                || !compatible
            {
                return Err(invalid());
            }
        }
        Ok(Self {
            indices,
            queue,
            affine,
        })
    }
    pub(super) fn affine(&self, ty: Type) -> bool {
        matches!(ty,Type::Record(id,_) if self.affine[id])
    }
    pub(super) fn get(&self, name: &str) -> Option<usize> {
        self.indices.get(name).copied()
    }
    pub(super) fn signature(&self, i: usize) -> Arc<Signature> {
        Arc::clone(&self.queue[i])
    }

    pub(super) fn layout(f: &Function, records: &[Record]) -> Result<Signature> {
        let public = f.public && f.name != "main";
        let symbol = if public {
            f.name.clone()
        } else {
            format!("pel_local.{}", f.name)
        };
        for ty in f.inputs.iter().map(|(_, t)| *t).chain(f.result.value()) {
            if let Type::Record(id, Mode::Owned) = ty {
                if records[id].groups_loans() {
                    return Err(format!(
                        "line {}: '{}' groups loans and must be borrowed for a call",
                        f.line,
                        records[id].label()
                    ));
                }
            }
        }
        let parameters = f
            .inputs
            .iter()
            .map(|(_, ty)| Layout::of(*ty, records))
            .collect::<Result<Vec<_>>>()?;
        let leaves = parameters.iter().flat_map(|layout| &layout.leaves);
        let by_address: Vec<_> = leaves.clone().map(|leaf| leaf.address).collect();
        let inputs: Vec<_> = leaves.map(|leaf| leaf.ty).collect();
        let result = f.result;
        let output = result
            .value()
            .map(|t| Layout::of(t, records))
            .transpose()?
            .filter(Layout::represented);
        if inputs.iter().any(|t| t.owned()) && f.effects == Effects::Pure {
            return Err(format!(
                "line {}: taking ownership requires allocation authority",
                f.line
            ));
        }
        if f.public
            && (parameters.iter().any(|p| {
                matches!(
                    p.ty,
                    Type::Record(..) | Type::Edit(_) | Type::Buffer(_) | Type::ScalarRef(..)
                )
            }) || output.is_some())
        {
            return Err(format!(
                "line {}: expose scalar results and slice parameters at the public ABI",
                f.line
            ));
        }
        if let Some(layout) = &output {
            if matches!(
                layout.ty,
                Type::Edit(_) | Type::ScalarRef(..) | Type::Record(_, Mode::Shared | Mode::Unique)
            ) {
                return Err(format!(
                    "line {}: return storage, a view or a record",
                    f.line
                ));
            }
        }

        Ok(Signature {
            symbol,
            cleanup: f.cleanup.as_ref().map(|op| op.name.clone()),
            by_address,
            parameters,
            output,
            public,
            inputs,
            result,
            effects: f.effects,
        })
    }
}
