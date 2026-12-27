use super::{Session, Update, Workspace};
use crate::llvm::{self, Abi, Address, Encoding};
use std::collections::BTreeSet;

#[derive(Debug, Default, Clone, Copy, Eq, PartialEq)]
pub struct Settings {
    pub width: usize,
    pub share_brands: bool,
    pub executable: bool,
    pub abi: Abi,
    pub address: Address,
    pub assume_inputs: bool,
    pub hooks: bool,
    pub linux: bool,
    pub ranges: bool,
}

impl Settings {
    fn options(self, symbol: &str) -> llvm::Options<'_> {
        llvm::Options {
            entry: self.executable.then_some(symbol),
            assume_inputs: self.assume_inputs,
            hooks: self.hooks,
            linux: self.linux,
            address: self.address,
            ranges: self.ranges,
            abi: self.abi,
        }
    }
}

#[derive(Debug)]
pub struct Emission {
    pub generation: u64,
    pub update: Update,
    pub total: usize,
    pub reset: bool,
    pub chunks: Vec<(usize, String)>,
}

#[derive(Default)]
pub struct Generator {
    session: Session,
    state: Option<(Settings, Encoding)>,
    generation: u64,
}

impl Generator {
    pub fn generate(
        &mut self,
        workspace: &mut Workspace,
        module: &str,
        symbol: &str,
        settings: Settings,
        previous: u64,
    ) -> Result<Emission, String> {
        let generation = self
            .generation
            .checked_add(1)
            .ok_or("generation overflow")?;
        let update = self
            .session
            .analyze_with(workspace, module, symbol, settings.share_brands)?;
        let program = self
            .session
            .program(workspace, module, symbol)
            .ok_or("inconsistent request")?;
        let options = settings.options(symbol);
        let reusable = self
            .state
            .take()
            .filter(|(old, _)| *old == settings && !update.rebuilt && self.generation == previous);
        let reset = reusable.is_none();
        let mut plan = if let Some((_, p)) = reusable {
            p
        } else {
            Encoding::new(program, &options)?
        };
        let count = program.graphs.len();
        if count == 0 {
            return Err("entry requires a concrete function".into());
        }
        let width = if settings.width == 0 {
            count
        } else {
            settings.width.min(count)
        };
        let total = count.div_ceil(width);
        let ids = if reset {
            (0..total).collect::<Vec<_>>()
        } else {
            plan.selection
                .update(program, &update.changed)
                .into_iter()
                .map(|i| i / width)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        };
        let mut chunks = Vec::with_capacity(ids.len());
        for id in ids {
            let start = id * width;
            chunks.push((
                id,
                plan.render(program, &options, start..(start + width).min(count))?,
            ));
        }
        self.state = Some((settings, plan));
        self.generation = generation;
        Ok(Emission {
            generation,
            update,
            total,
            reset,
            chunks,
        })
    }
}
