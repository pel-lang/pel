use super::{Access, Unit, Width};
use crate::arm::word;

pub const INPUTS: usize = 20;
pub const LONGEST: u64 = 1 << 63;
pub const GHOST: usize = 40;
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

#[derive(Clone, Debug)]
pub struct Buffer {
    pub name: String,
    pub region: Region,
    pub access: Access,
    pub unit: Unit,
    pub fixed: Option<u64>,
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
}

#[derive(Clone, Debug)]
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

#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub buffers: Vec<Buffer>,
    pub scalars: Vec<Scalar>,
    pub stack: Option<u64>,
    pub cleared: bool,
    pub words: Vec<String>,
}

impl Signature {
    pub fn has_writes(&self) -> bool {
        self.buffers.iter().any(|b| b.access == Access::Write)
    }
    pub fn slots(&self) -> usize {
        let scalars = self.scalars.iter().filter(|s| !s.shade());
        2 * self.real().count() + scalars.count()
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
        match stride {
            1 => word(region.length()),
            stride => format!("{} * {stride}", word(region.length())),
        }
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
        self.slots().saturating_sub(REGISTERS)
    }
    pub fn called(&self, program: bool) -> Result<(), String> {
        if program {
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
        if self.dark() > LIT {
            return Err("at most 32 ghost parameters".into());
        }
        let far = |b: &Buffer| b.fixed.is_some() && b.region.length() >= DIRECT;
        if self.real().any(far) {
            return Err("a local array must lie in the first twelve words of its function: slices and arrays take two words each".into());
        }
        if self
            .stack
            .is_some_and(|n| n == 0 || n % 16 != 0 || n > STACK)
        {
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
