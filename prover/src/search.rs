#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Search {
    pub regs: bool,
    pub order: bool,
    pub open: bool,
    pub chain: bool,
    pub loops: bool,
    pub codemap: bool,
}

impl Search {
    pub const OPTIONS: [&'static str; 6] = [
        "PEL_REG_CACHE",
        "PEL_TRY_ORDER",
        "PEL_OPEN_RULES",
        "PEL_EDIT_CHAIN",
        "PEL_EDIT_LOOPS",
        "PEL_EDIT_CODEMAP",
    ];

    pub fn read(on: impl FnMut(&str) -> bool) -> Self {
        let [regs, order, open, chain, loops, codemap] = Self::OPTIONS.map(on);
        Self { regs, order, open, chain, loops, codemap }
    }

    pub fn key(self) -> [u8; 6] {
        [self.regs, self.order, self.open, self.chain, self.loops, self.codemap].map(u8::from)
    }
}
