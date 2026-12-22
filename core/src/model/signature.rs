use super::{Access, Width};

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
    pub fn add_buffer(&mut self, name: String, access: Access) {
        self.buffers.push(Buffer {
            name,
            region: Region(self.slots()),
            access,
        });
    }
    pub fn add_scalar(&mut self, name: String, width: Width) {
        self.scalars.push(Scalar {
            name,
            slot: self.slots(),
            width,
        });
    }
    pub fn validate(&self) -> Result<(), String> {
        if self.slots() > 8 {
            return Err("too many input words".into());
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
