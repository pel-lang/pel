use super::{Access, Unit, Width};
use crate::arm::word;

pub const INPUTS: usize = 20;
pub const LONGEST: u64 = 1 << 63;
pub const PARAMETERS: usize = 256;
pub const MAPPINGS: usize = 20;
pub const GHOST: usize = PARAMETERS + MAPPINGS;
pub const WORDS: usize = GHOST + 1;
pub const STREAMS: usize = GHOST + 10;
pub const GHOSTS: usize = GHOST + 23;
pub const TABLES: usize = GHOSTS + 1;
pub const SHADES: usize = 4096;
pub const LIT: usize = SHADES + 64;
pub const DIRECT: usize = 12;
pub const REGISTERS: usize = 8;
pub const STACK: u64 = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Region(pub usize);

impl Region {
    pub fn length(self) -> usize {
        self.0 + 1
    }
    pub fn shade(self) -> bool {
        (SHADES..LIT).contains(&self.0)
    }
}

pub fn address(name: &str) -> String {
    format!("address({name})")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Count {
    pub slot: usize,
    pub times: u64,
    pub plus: u64,
}

impl Count {
    pub fn of(slot: usize) -> Self {
        let (times, plus) = (1, 0);
        Self { slot, times, plus }
    }
    pub fn plain(self) -> Option<usize> {
        (self == Self::of(self.slot)).then_some(self.slot)
    }
    pub fn value(self, n: u64) -> Option<u64> {
        n.checked_mul(self.times)?.checked_add(self.plus)
    }
    pub fn text(self, own: &str) -> String {
        let own = match self.times {
            1 => own.to_string(),
            times => format!("{own} * {times}"),
        };
        match self.plus {
            0 => own,
            plus => format!("({own} + {plus})"),
        }
    }
    pub fn room(self, stride: u64) -> String {
        match (self.text(&word(self.slot)), stride) {
            (text, 1) => text,
            (text, stride) => format!("{text} * {stride}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Buffer {
    pub name: String,
    pub region: Region,
    pub access: Access,
    pub unit: Unit,
    pub fixed: Option<u64>,
    pub known: bool,
    pub sized: Option<Count>,
    pub ghost: bool,
    pub crew: bool,
}

impl Buffer {
    pub fn table(&self) -> bool {
        (TABLES..SHADES).contains(&self.region.0)
    }
    pub fn shade(&self) -> bool {
        self.region.shade()
    }
    pub fn stream(&self) -> bool {
        self.ghost && self.region.0 < TABLES
    }
    pub fn words(&self) -> usize {
        match self.known {
            true => 1,
            false => 2,
        }
    }
    pub fn count(&self) -> Count {
        self.sized.unwrap_or(Count::of(self.region.length()))
    }
    pub fn length(&self) -> Option<usize> {
        (!self.known).then(|| self.region.length())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scalar {
    pub name: String,
    pub slot: usize,
    pub width: Width,
}

impl Scalar {
    pub fn shade(&self) -> bool {
        self.slot >= SHADES
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Beside {
    pub page: Option<u64>,
    pub all: Vec<(u64, String, Vec<u8>)>,
}

impl Beside {
    pub fn of(&self, name: &str) -> Option<u64> {
        self.all.iter().find(|x| x.1 == name).map(|x| x.0)
    }

    pub fn defined(&self, lead: &str, asked: &str) -> String {
        let given = "(R:num -> bool) (W:num -> bool)";
        let mut out = String::new();
        let page = self.page.map(|n| format!("MOD p 4096 = {n}"));
        let mut facts = page.into_iter().collect::<Vec<_>>();
        for (k, (far, _, bytes)) in self.all.iter().enumerate() {
            let text = crate::flow::data::literal(bytes);
            out.push_str(&format!("define {lead}held{k} = {text};\n"));
            facts.push(format!("constant_at (WADD p {far}) {lead}held{k} R W h"));
        }
        let facts = facts.join(" /\\ ");
        out + &format!("define {lead}beside p {given} (h:num -> num) = {facts};\ndefine {asked}_here p {given} (r:num -> num) (h:num -> num) = {asked} R W r h /\\ {lead}beside p R W h;\n")
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Returned {
    pub source: Region,
    pub access: Access,
    pub slot: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Signature {
    pub returned: Vec<Returned>,
    pub buffers: Vec<Buffer>,
    pub scalars: Vec<Scalar>,
    pub stack: Option<u64>,
    pub cleared: bool,
    pub extended: Vec<(String, bool)>,
    pub beside: Beside,
    pub twins: Vec<(usize, usize)>,
    pub addressed: bool,
    pub words: Vec<String>,
}

impl Signature {
    pub fn has_writes(&self) -> bool {
        self.buffers.iter().any(|b| b.access == Access::Write)
    }
    pub(crate) fn argument_index(&self, region: Region) -> usize {
        let slices = self.real().filter(|b| b.region.0 < region.0).count();
        let scalars = self.scalars.iter().filter(|s| s.slot < region.0).count();
        slices + scalars
    }

    pub fn slots(&self) -> usize {
        let scalars = self.scalars.iter().filter(|s| !s.shade());
        let words = self.real().map(Buffer::words);
        words.sum::<usize>() + scalars.count()
    }
    pub fn places(&self) -> impl Iterator<Item = (String, usize)> + '_ {
        let all = self
            .placed()
            .filter(|b| self.addressed && !b.ghost && !b.table());
        all.map(|b| (address(&b.name), b.region.0))
    }
    pub fn twin(&self, a: usize, b: usize) -> Option<(usize, usize)> {
        let mut all = self.twins.iter().copied();
        all.find(|&pair| pair == (a, b) || pair == (b, a))
    }
    pub fn gap(&self, h: usize, g: usize) -> String {
        let (first, last) = (h.min(g), h.max(g));
        let [first, last] = [first, last].map(|slot| {
            let own = self.buffers.iter().find(|b| b.region.0 == slot);
            let room = own.map_or(String::new(), |b| self.room(b.region));
            format!("({}) ({room})", crate::arm::word(slot))
        });
        format!("separate {first} {last}")
    }
    pub fn real(&self) -> impl Iterator<Item = &Buffer> {
        self.buffers.iter().filter(|b| !b.ghost)
    }
    pub fn placed(&self) -> impl Iterator<Item = &Buffer> + Clone {
        self.buffers.iter().filter(|b| !b.shade())
    }
    pub fn add_history(&mut self, words: &[String], streams: &[String]) {
        self.words = words.to_vec();
        for (k, name) in streams.iter().enumerate() {
            self.buffers.push(Buffer {
                name: name.clone(),
                region: Region(STREAMS + 2 * k),
                access: Access::Read,
                unit: Unit::BYTE,
                fixed: None,
                known: false,
                sized: None,
                ghost: true,
                crew: false,
            });
        }
    }
    pub fn add_table(&mut self, k: usize, name: String, unit: Unit, count: u64) {
        self.buffers.push(Buffer {
            name,
            region: Region(TABLES + 2 * k),
            access: Access::Read,
            unit,
            fixed: Some(count),
            known: false,
            sized: None,
            ghost: true,
            crew: false,
        });
    }
    fn dark(&self) -> usize {
        let buffers = self.buffers.iter().filter(|b| b.shade()).count();
        let scalars = self.scalars.iter().filter(|s| s.shade()).count();
        SHADES + 2 * (buffers + scalars)
    }
    pub fn shaded(&self) -> bool {
        self.dark() > SHADES
    }
    pub fn add_shade(&mut self, name: String, unit: Unit) {
        let region = Region(self.dark());
        self.buffers.push(Buffer {
            name,
            region,
            access: Access::Read,
            unit,
            fixed: None,
            known: false,
            sized: None,
            ghost: true,
            crew: false,
        });
    }
    pub fn add_dark(&mut self, name: String, width: Width) {
        let slot = self.dark() + 1;
        self.scalars.push(Scalar { name, slot, width });
    }
    pub fn buffer(&self, name: &str) -> Option<&Buffer> {
        self.buffers.iter().find(|b| b.name == name)
    }
    pub fn scalar(&self, slot: usize) -> Option<Width> {
        self.scalars
            .iter()
            .find(|v| v.slot == slot)
            .map(|v| v.width)
    }
    pub fn unit(&self, region: Region) -> Unit {
        self.buffers
            .iter()
            .find(|b| b.region == region)
            .map_or(Unit::BYTE, |b| b.unit)
    }
    pub fn fixed(&self, region: Region) -> Option<u64> {
        let found = self.buffers.iter().find(|b| b.region == region);
        found.and_then(|b| b.fixed)
    }
    pub fn known(&self, region: Region) -> Option<u64> {
        let found = self.buffers.iter().find(|b| b.region == region);
        found.filter(|b| b.known).and_then(|b| b.fixed)
    }
    pub fn add_known(&mut self, name: String, access: Access, unit: Unit, count: u64) {
        self.add_buffer(name, access, unit);
        if let Some(own) = self.buffers.last_mut() {
            own.fixed = Some(count);
            own.known = true;
        }
    }
    pub fn size(&self, region: Region) -> Count {
        let found = self.buffers.iter().find(|b| b.region == region);
        found.map_or(Count::of(region.length()), Buffer::count)
    }
    pub fn add_sized(&mut self, name: String, access: Access, unit: Unit, size: Option<Count>) {
        self.add_buffer(name, access, unit);
        if let Some(own) = self.buffers.last_mut() {
            own.known = true;
            own.sized = size;
        }
    }
    pub fn resize(
        &mut self,
        name: &str,
        (count, times, plus): (&str, u64, u64),
    ) -> Result<(), String> {
        if self.buffer(count).is_some() {
            return Err(format!(
                "the length of '{name}' is a number, and '{count}' is a slice"
            ));
        }
        let own = self.scalars.iter().find(|s| s.name == count);
        let own = own.ok_or_else(|| {
            format!("the length of '{name}' names '{count}', and that is no constant and no number among the parameters")
        })?;
        if own.shade() {
            return Err(format!(
                "the length of '{name}' has to be passed, and '{count}' is a ghost"
            ));
        }
        if !matches!(
            own.width,
            Width::Byte | Width::Half | Width::Long | Width::Word
        ) {
            return Err(format!("the length of '{name}' is a usize, u8, u16, u32 or u64, and '{count}' has another type"));
        }
        let slot = own.slot;
        let size = self.buffer(name).map_or(1, |b| b.unit.stride);
        let one = u128::from(times) + u128::from(plus);
        if one * u128::from(size) >= 1 << 63 {
            return Err(format!(
                "the length of '{name}' would be too large for memory if '{count}' is 1"
            ));
        }
        let count = Count { slot, times, plus };
        let found = self.buffers.iter_mut().filter(|b| b.name == name);
        found.for_each(|b| b.sized = Some(count));
        Ok(())
    }
    pub fn add_local(&mut self, name: String, unit: Unit, count: u64) {
        self.add_buffer(name, Access::Write, unit);
        if let Some(own) = self.buffers.last_mut() {
            own.fixed = Some(count);
        }
    }
    pub fn room(&self, region: Region) -> String {
        let stride = self.unit(region).stride;
        if let Some(count) = self.fixed(region) {
            return (count * stride).to_string();
        }
        self.size(region).room(stride)
    }
    pub fn wide(&self) -> bool {
        self.buffers.iter().any(|b| b.unit != Unit::BYTE)
    }
    pub fn add_buffer(&mut self, name: String, access: Access, unit: Unit) {
        self.buffers.push(Buffer {
            name,
            region: Region(self.slots()),
            access,
            unit,
            fixed: None,
            known: false,
            sized: None,
            ghost: false,
            crew: false,
        });
    }
    pub fn enlist(&mut self, name: &str) {
        let own = self.buffers.iter_mut().filter(|b| b.name == name);
        own.for_each(|b| b.crew = true);
    }
    pub fn crew(&self) -> Option<Region> {
        self.buffers.iter().find(|b| b.crew).map(|b| b.region)
    }
    pub fn add_scalar(&mut self, name: String, width: Width) {
        self.scalars.push(Scalar {
            name,
            slot: self.slots(),
            width,
        });
    }
    pub fn stacked(&self) -> usize {
        match self.crew() {
            Some(_) => 0,
            None => self.slots().saturating_sub(REGISTERS),
        }
    }
    pub fn called(&self, program: bool) -> Result<(), String> {
        if program && (self.crew().is_some() || self.slots() > DIRECT) {
            return self.exported(true);
        }
        let narrow = |s: &&Scalar| s.slot >= REGISTERS && !s.shade() && s.width != Width::Word;
        if let Some(own) = self.scalars.iter().find(narrow) {
            return Err(format!(
                "'{}' is argument word {}: from the ninth on, a number must be usize or u64",
                own.name,
                own.slot + 1
            ));
        }
        self.validate()
    }
    pub fn exported(&self, program: bool) -> Result<(), String> {
        if self.slots() > if program { DIRECT } else { REGISTERS } {
            return Err("too many input words".into());
        }
        self.validate()
    }
    pub fn validate(&self) -> Result<(), String> {
        if self.slots() > INPUTS {
            return Err("too many input words".into());
        }
        let far = |b: &Buffer| b.fixed.is_some() && !b.known && b.region.length() >= DIRECT;
        if self.real().any(far) {
            return Err("a local array must lie in the first twelve words of its function: slices and arrays take two words each".into());
        }
        self.layout()
    }
    pub(crate) fn layout(&self) -> Result<(), String> {
        if self.slots() > PARAMETERS {
            return Err(format!(
                "too many input words and local slots, at most {PARAMETERS}"
            ));
        }
        if self.dark() > LIT {
            return Err("at most 32 ghost parameters".into());
        }
        if self.stack.is_some_and(|n| n % 16 != 0 || n > STACK) {
            return Err("a stack bound is a multiple of 16 bytes up to 1048576".into());
        }
        let mut names = std::collections::BTreeSet::from(["result"]);
        for name in self
            .buffers
            .iter()
            .map(|b| &b.name)
            .chain(self.scalars.iter().map(|a| &a.name))
        {
            if !names.insert(name.as_str()) {
                return Err(format!("reserved or repeated binding '{name}'"));
            }
        }
        Ok(())
    }
}
