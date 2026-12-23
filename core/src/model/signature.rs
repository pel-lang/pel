use super::{Access, Size, Width};

pub const INPUTS: usize = 20;
pub const DIRECT: usize = 12;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Region(pub usize);

impl Region {
    pub fn length(self) -> usize {
        self.0 + 1
    }
}

#[derive(Clone, Debug)]
pub struct Buffer {
    pub name: String,
    pub region: Region,
    pub access: Access,
    pub unit: Size,
}

#[derive(Clone, Debug)]
pub struct Scalar {
    pub name: String,
    pub slot: usize,
    pub width: Width,
}

#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub buffers: Vec<Buffer>,
    pub scalars: Vec<Scalar>,
}

impl Signature {
    pub fn has_writes(&self) -> bool {
        self.buffers.iter().any(|b| b.access == Access::Write)
    }
    pub fn slots(&self) -> usize {
        2 * self.buffers.len() + self.scalars.len()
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
    pub fn unit(&self, region: Region) -> Size {
        self.buffers
            .iter()
            .find(|b| b.region == region)
            .map_or(Size::Byte, |b| b.unit)
    }
    pub fn room(&self, region: Region) -> String {
        match self.unit(region) {
            Size::Byte => format!("r {}", region.length()),
            unit => format!("r {} * {}", region.length(), unit.bytes()),
        }
    }
    pub fn wide(&self) -> bool {
        self.buffers.iter().any(|b| b.unit != Size::Byte)
    }
    pub fn add_buffer(&mut self, name: String, access: Access, unit: Size) {
        self.buffers.push(Buffer {
            name,
            region: Region(self.slots()),
            access,
            unit,
        });
    }
    pub fn add_scalar(&mut self, name: String, width: Width) {
        self.scalars.push(Scalar {
            name,
            slot: self.slots(),
            width,
        });
    }
    pub fn exported(&self) -> Result<(), String> {
        if self.slots() > 8 {
            return Err("too many input words".into());
        }
        self.validate()
    }
    pub fn validate(&self) -> Result<(), String> {
        if self.slots() > INPUTS {
            return Err("too many input words".into());
        }
        if self.buffers.iter().any(|b| b.region.length() >= DIRECT) {
            return Err("a slice must lie in the first twelve input words".into());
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
