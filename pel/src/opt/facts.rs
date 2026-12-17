#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Facts {
    Off,
    Ranges,
    Memory,
    Scalar,
    Select,
    Lanes,
    Exports,
    Forward,
    Transfer,
    Equation,
    Auto,
}

impl Facts {
    fn parse(name: &str) -> Result<Self, String> {
        match name {
            "0" => Ok(Self::Off),
            "1" => Ok(Self::Ranges),
            "memory" => Ok(Self::Memory),
            "scalar" => Ok(Self::Scalar),
            "select" => Ok(Self::Select),
            "lanes" => Ok(Self::Lanes),
            "exports" => Ok(Self::Exports),
            "forward" => Ok(Self::Forward),
            "equation" => Ok(Self::Equation),
            "transfer" => Ok(Self::Transfer),
            "auto" => Ok(Self::Auto),
            _ => Err(format!("unknown PEL_FACTS setting {name}")),
        }
    }

    pub(crate) fn read() -> Result<Self, String> {
        if std::env::var("PEL_OPT").as_deref() != Ok("guided") {
            return Ok(Self::Off);
        }
        match std::env::var("PEL_FACTS") {
            Ok(name) => Self::parse(&name),
            Err(std::env::VarError::NotPresent) => Ok(Self::Ranges),
            Err(_) => Err("invalid PEL_FACTS setting".into()),
        }
    }

    pub(crate) fn memory(self) -> bool {
        matches!(self, Self::Memory | Self::Auto)
    }

    pub(crate) fn exports(self) -> bool {
        matches!(self, Self::Exports | Self::Forward | Self::Transfer | Self::Equation | Self::Auto)
    }

    pub(crate) fn forward(self) -> bool {
        matches!(self, Self::Forward | Self::Transfer | Self::Equation | Self::Auto)
    }

    pub(crate) fn transfer(self) -> bool {
        matches!(self, Self::Transfer | Self::Auto)
    }

    pub(crate) fn select(self) -> bool {
        matches!(self, Self::Select | Self::Auto)
    }

    pub(crate) fn scans(self) -> bool {
        self == Self::Scalar || self.lanes() || self.select()
    }

    pub(crate) fn lanes(self) -> bool {
        matches!(self, Self::Lanes | Self::Auto)
    }
}

#[cfg(test)]
mod tests {
    use super::Facts;

    #[test]
    fn combinations_are_explicit() {
        for (name, mask) in [
            ("0", 0),
            ("1", 1),
            ("memory", 3),
            ("scalar", 5),
            ("lanes", 13),
            ("exports", 17),
            ("select", 37),
            ("forward", 81),
            ("transfer", 209),
            ("auto", 255),
            ("equation", 337),
        ] {
            let selected = Facts::parse(name).unwrap();
            let flags = [
                selected != Facts::Off,
                selected.memory(),
                selected.scans(),
                selected.lanes(),
                selected.exports(),
                selected.select(),
                selected.forward(),
                selected.transfer(),
                selected == Facts::Equation,
            ];
            for (i, value) in flags.iter().enumerate() {
                assert_eq!(*value, mask & (1 << i) != 0, "{name} {i}");
            }
        }
        for invalid in ["", "unknown", "all", "lanes,memory", "false"] {
            assert!(Facts::parse(invalid).is_err());
        }
    }
}
