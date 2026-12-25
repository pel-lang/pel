use super::{Reg, SLOT};
use crate::model::Size;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trio {
    Add,
    Sub,
    Mul,
    AddMul,
    SubMul,
    Equal,
    Above,
    Least,
    Max,
    Min,
    And,
    Or,
    Xor,
    Pick,
    Even,
    Odd,
    ZipLow,
    ZipHigh,
    Look,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vector {
    Three(Trio, Size, Reg, Reg, Reg),
    By(Trio, Reg, Reg, Reg, u8),
    Spread(Size, Reg, Reg),
    Take(Size, Reg, Reg, u8),
    Set(Reg, Reg),
    Sum(Size, Reg, Reg),
    SumSigned(Size, Reg, Reg),
    Largest(Size, Reg, Reg),
    Left(Size, Reg, Reg, u8),
    Right(Size, Reg, Reg, u8),
    Read(Reg, Reg, u16),
    Write(Reg, Reg, u16),
    Reach(Reg, Reg, Reg),
    Put(Reg, Reg, Reg),
}

impl Trio {
    fn term(self, size: Size, [d, n, m]: [Reg; 3]) -> String {
        let narrow = match (self, size) {
            (Self::Add, Size::Word) => Some("Vadd4"),
            (Self::Equal, Size::Byte) => Some("Vceq"),
            (Self::Above, Size::Byte) => Some("Vhi"),
            (Self::Min, Size::Byte) => Some("Vmin"),
            (Self::And, _) => Some("Vand"),
            (Self::Xor, _) => Some("Veor"),
            _ => None,
        };
        if let Some(name) = narrow {
            return format!("Vector ({name} {d} {n} {m})");
        }
        let form = match self {
            Self::Add => "0 16",
            Self::Sub => "1 16",
            Self::Mul => "0 19",
            Self::AddMul => "0 18",
            Self::SubMul => "1 18",
            Self::Equal => "1 17",
            Self::Above => "1 6",
            Self::Least => "1 7",
            Self::Max => "1 12",
            Self::Min => "1 13",
            Self::Pick => return format!("Wide (Wlogic 1 1 {d} {n} {m})"),
            Self::Even => return format!("Wide (Wmix 1 {} {d} {n} {m})", size as u8),
            Self::Odd => return format!("Wide (Wmix 5 {} {d} {n} {m})", size as u8),
            Self::ZipLow => return format!("Wide (Wmix 3 {} {d} {n} {m})", size as u8),
            Self::ZipHigh => return format!("Wide (Wmix 7 {} {d} {n} {m})", size as u8),
            Self::Look => return format!("Wide (Wtable {d} {n} {m})"),
            _ => return format!("Wide (Wlogic 0 2 {d} {n} {m})"),
        };
        format!("Wide (Wthree {form} {} {d} {n} {m})", size as u8)
    }

    fn base(self, size: Size) -> u32 {
        let form = match self {
            Self::Add => 0x4e208400,
            Self::Sub => 0x6e208400,
            Self::Mul => 0x4e209c00,
            Self::AddMul => 0x4e209400,
            Self::SubMul => 0x6e209400,
            Self::Equal => 0x6e208c00,
            Self::Above => 0x6e203400,
            Self::Least => 0x6e203c00,
            Self::Max => 0x6e206400,
            Self::Min => 0x6e206c00,
            Self::Even => 0x4e001800,
            Self::Odd => 0x4e005800,
            Self::ZipLow => 0x4e003800,
            Self::ZipHigh => 0x4e007800,
            Self::Look => return 0x4e000000,
            Self::And => return 0x4e201c00,
            Self::Or => return 0x4ea01c00,
            Self::Xor => return 0x6e201c00,
            Self::Pick => return 0x6e601c00,
        };
        form | (size as u32) << 22
    }

    pub fn tied(self) -> bool {
        matches!(self, Self::AddMul | Self::SubMul | Self::Pick)
    }
}

impl Vector {
    pub fn copy(d: Reg, n: Reg) -> Self {
        Self::Three(Trio::Or, Size::Byte, d, n, n)
    }

    pub fn zero(d: Reg) -> Self {
        Self::Three(Trio::Xor, Size::Byte, d, d, d)
    }

    pub fn written(self) -> Option<Reg> {
        use Vector::*;
        match self {
            Three(_, _, d, ..) | By(_, d, ..) | Spread(_, d, _) | Take(_, d, ..) | Set(d, _) => {
                Some(d)
            }
            Sum(_, d, _)
            | SumSigned(_, d, _)
            | Largest(_, d, _)
            | Left(_, d, ..)
            | Right(_, d, ..) => Some(d),
            Read(d, ..) | Reach(d, ..) => Some(d),
            Write(..) | Put(..) => None,
        }
    }

    pub fn encode(self) -> u32 {
        use Vector::*;
        let v = |r: Reg| u32::from(r - SLOT);
        let x = u32::from;
        let two = |d: u32, n: u32| n << 5 | d;
        let lane = |size: Size, i: u8| (2 * u32::from(i) + 1) << (16 + size as u32);
        let bits = |size: Size| 8 * size.bytes() as u32;
        match self {
            Three(op, size, d, n, m) => op.base(size) | v(m) << 16 | two(v(d), v(n)),
            By(op, d, n, m, i) => {
                let form = match op {
                    Trio::AddMul => 0x6f800000,
                    Trio::SubMul => 0x6f804000,
                    _ => 0x4f808000,
                };
                let i = u32::from(i);
                form | (i & 1) << 21 | (i >> 1) << 11 | v(m) << 16 | two(v(d), v(n))
            }
            Spread(size, d, n) => 0x4e000c00 | lane(size, 0) | two(v(d), x(n)),
            Set(d, n) => 0x4e081c00 | two(v(d), x(n)),
            Take(size @ Size::Double, d, n, i) => 0x4e003c00 | lane(size, i) | two(x(d), v(n)),
            Take(size, d, n, i) => 0x0e003c00 | lane(size, i) | two(x(d), v(n)),
            SumSigned(size, d, n) => 0x4e303800 | (size as u32) << 22 | two(v(d), v(n)),
            Sum(size, d, n) => 0x6e303800 | (size as u32) << 22 | two(v(d), v(n)),
            Largest(size, d, n) => 0x6e30a800 | (size as u32) << 22 | two(v(d), v(n)),
            Left(size, d, n, k) => 0x4f005400 | (bits(size) + u32::from(k)) << 16 | two(v(d), v(n)),
            Right(size, d, n, k) => {
                0x6f000400 | (2 * bits(size) - u32::from(k)) << 16 | two(v(d), v(n))
            }
            Read(d, n, off) => 0x3dc00000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
            Write(d, n, off) => 0x3d800000 | u32::from(off / 16) << 10 | two(v(d), x(n)),
            Reach(d, n, m) => 0x3ce06800 | x(m) << 16 | two(v(d), x(n)),
            Put(d, n, m) => 0x3ca06800 | x(m) << 16 | two(v(d), x(n)),
        }
    }

    pub fn term(self) -> String {
        use Vector::*;
        let v = |r: Reg| r - SLOT;
        let bits = |size: Size| 8 * size.bytes() as u8;
        let wide = |text: String| format!("Wide ({text})");
        match self {
            Three(op, size, d, n, m) => op.term(size, [v(d), v(n), v(m)]),
            By(op, d, n, m, i) => {
                let form = match op {
                    Trio::AddMul => "1 0",
                    Trio::SubMul => "1 4",
                    _ => "0 8",
                };
                let (low, high) = (i & 1, i >> 1);
                let [d, n, m] = [d, n, m].map(v);
                wide(format!("Wpart {form} {low} {high} {d} {n} {m}"))
            }
            Spread(size, d, n) => wide(format!("Wdup {} {} {n}", size.bytes(), v(d))),
            Take(Size::Byte, d, n, 0) => format!("Vector (Vmov {d} {})", v(n)),
            Take(Size::Double, d, n, 1) => format!("Vector (Vmovh {d} {})", v(n)),
            Set(d, n) => wide(format!("Wput 8 {} {n}", v(d))),
            Take(size, d, n, i) => {
                let place = (2 * i + 1) << size as u8;
                let whole = u8::from(size == Size::Double);
                wide(format!("Wget {whole} {place} {d} {}", v(n)))
            }
            SumSigned(size, d, n) => wide(format!("Wsum 0 {} {} {}", size as u8, v(d), v(n))),
            Sum(size, d, n) => wide(format!("Wsum 1 {} {} {}", size as u8, v(d), v(n))),
            Largest(size, d, n) => wide(format!("Wmost 1 0 {} {} {}", size as u8, v(d), v(n))),
            Left(Size::Word, d, n, k) => format!("Vector (Vshl4 {} {} {k})", v(d), v(n)),
            Left(size, d, n, k) => {
                wide(format!("Wshift 0 10 {} {} {}", bits(size) + k, v(d), v(n)))
            }
            Right(size, d, n, k) => {
                let k = 2 * u16::from(bits(size)) - u16::from(k);
                wide(format!("Wshift 1 0 {k} {} {}", v(d), v(n)))
            }
            Read(d, n, off) => wide(format!("Wq 1 {} {n} {}", v(d), off / 16)),
            Write(d, n, off) => wide(format!("Wq 0 {} {n} {}", v(d), off / 16)),
            Reach(d, n, m) => format!("Vector (Vldr 16 {} {n} {m})", v(d)),
            Put(d, n, m) => wide(format!("Wqfar 0 {} {n} {m} 0", v(d))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Lanes, Reg, SLOT};
    use super::{Trio, Vector};
    use crate::model::Size;
    use std::process::Command;

    const SIZES: [Size; 4] = [Size::Byte, Size::Half, Size::Word, Size::Double];
    const PLACES: [[Reg; 3]; 4] = [[0, 1, 2], [31, 0, 15], [5, 31, 16], [18, 9, 31]];

    fn shape(size: Size) -> (&'static str, char) {
        match size {
            Size::Byte => ("16b", 'b'),
            Size::Half => ("8h", 'h'),
            Size::Word => ("4s", 's'),
            _ => ("2d", 'd'),
        }
    }

    fn threes(out: &mut Vec<(u32, String)>, [d, n, m]: [Reg; 3]) {
        use Trio::*;
        let v = |r: Reg| r + SLOT;
        for size in SIZES {
            let all = shape(size).0;
            for (op, name) in [
                (Add, "add"),
                (Sub, "sub"),
                (Mul, "mul"),
                (AddMul, "mla"),
                (SubMul, "mls"),
                (Equal, "cmeq"),
                (Above, "cmhi"),
                (Least, "cmhs"),
                (Max, "umax"),
                (Min, "umin"),
                (And, "and"),
                (Or, "orr"),
                (Xor, "eor"),
                (Pick, "bsl"),
                (Even, "uzp1"),
                (Odd, "uzp2"),
                (ZipLow, "zip1"),
                (ZipHigh, "zip2"),
            ] {
                let narrow = matches!(op, Mul | AddMul | SubMul | Max | Min);
                if narrow && matches!(size, Size::Double) {
                    continue;
                }
                let all = match op {
                    And | Or | Xor | Pick => "16b",
                    _ => all,
                };
                let made = Vector::Three(op, size, v(d), v(n), v(m));
                let text = format!("{name} v{d}.{all}, v{n}.{all}, v{m}.{all}");
                out.push((made.encode(), text));
            }
        }
        for i in 0..4 {
            for (op, name) in [(AddMul, "mla"), (SubMul, "mls"), (Mul, "mul")] {
                let made = Vector::By(op, v(d), v(n), v(m), i);
                let text = format!("{name} v{d}.4s, v{n}.4s, v{m}.s[{i}]");
                out.push((made.encode(), text));
            }
        }
    }

    fn twos(out: &mut Vec<(u32, String)>, [d, n, _]: [Reg; 3]) {
        let v = |r: Reg| r + SLOT;
        let mut add = |made: Vector, text: String| out.push((made.encode(), text));
        for size in SIZES {
            let (all, one) = shape(size);
            let bits = 8 * size.bytes() as u8;
            let wide = matches!(size, Size::Double);
            let w = if wide { 'x' } else { 'w' };
            let (x, y) = (d.min(28), n.min(28));
            add(
                Vector::Spread(size, v(d), y),
                format!("dup v{d}.{all}, {w}{y}"),
            );
            if wide {
                add(Vector::Set(v(d), y), format!("ins v{d}.d[0], x{y}"));
            }
            for i in 0..16 / size.bytes() as u8 {
                let text = format!("umov {w}{x}, v{n}.{one}[{i}]");
                add(Vector::Take(size, x, v(n), i), text);
            }
            for k in 0..bits {
                let text = format!("shl v{d}.{all}, v{n}.{all}, #{k}");
                add(Vector::Left(size, v(d), v(n), k), text);
            }
            for k in 1..=bits {
                let text = format!("ushr v{d}.{all}, v{n}.{all}, #{k}");
                add(Vector::Right(size, v(d), v(n), k), text);
            }
            if !wide {
                let up = ['h', 's', 'd'][size as usize];
                add(
                    Vector::Sum(size, v(d), v(n)),
                    format!("uaddlv {up}{d}, v{n}.{all}"),
                );
                add(
                    Vector::SumSigned(size, v(d), v(n)),
                    format!("saddlv {up}{d}, v{n}.{all}"),
                );
                add(
                    Vector::Largest(size, v(d), v(n)),
                    format!("umaxv {one}{d}, v{n}.{all}"),
                );
            }
        }
        for off in (0..=65520).step_by(16) {
            let y = n.min(28);
            add(
                Vector::Read(v(d), y, off),
                format!("ldr q{d}, [x{y}, #{off}]"),
            );
            add(
                Vector::Write(v(d), y, off),
                format!("str q{d}, [x{y}, #{off}]"),
            );
        }
    }

    fn bytes(out: &mut Vec<(u32, String)>, [d, n, m]: [Reg; 3]) {
        let v = |r: Reg| r + SLOT;
        for (made, name) in [
            (Lanes::Same(v(d), v(n), v(m)), "cmeq"),
            (Lanes::Least(v(d), v(n), v(m)), "umin"),
            (Lanes::Above(v(d), v(n), v(m)), "cmhi"),
            (Lanes::Differ(v(d), v(n), v(m)), "eor"),
        ] {
            let text = format!("{name} v{d}.16b, v{n}.16b, v{m}.16b");
            out.push((made.encode(), text));
        }
        let made = Vector::Three(Trio::Look, Size::Byte, v(d), v(n), v(m));
        let text = format!("tbl v{d}.16b, {{v{n}.16b}}, v{m}.16b");
        out.push((made.encode(), text));
        let made = Lanes::Narrow(v(d), v(n));
        out.push((made.encode(), format!("shrn v{d}.8b, v{n}.8h, #4")));
        let (x, y) = (n.min(28), m.min(28));
        for (made, name) in [
            (Vector::Reach(v(d), x, y), "ldr"),
            (Vector::Put(v(d), x, y), "str"),
        ] {
            out.push((made.encode(), format!("{name} q{d}, [x{x}, x{y}]")));
        }
        let made = Lanes::Quad(v(d), x, y);
        let text = format!("ldr q{d}, [x{x}, x{y}]");
        out.push((made.encode(), text));
    }

    #[test]
    fn vectors_are_encoded_as_the_assembler_does() {
        let mut all = Vec::new();
        for place in PLACES {
            threes(&mut all, place);
            twos(&mut all, place);
            bytes(&mut all, place);
        }
        let folder = std::env::temp_dir().join(format!("pel-vectors-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("a folder");
        let (source, object) = (folder.join("all.s"), folder.join("all.o"));
        let mark = [0x9e37_79b9_u32, 0x7f4a_7c15, 0xf39c_c060, 0x5ced_c834];
        let words = mark.map(|w| format!(".long {w:#x}\n")).concat();
        let lines = all.iter().map(|row| format!("{}\n", row.1));
        let text = format!(".text\n{words}{}", lines.collect::<String>());
        std::fs::write(&source, text).expect("a written file");
        let run = Command::new("cc")
            .args(["-c", "-o"])
            .args([&object, &source])
            .output()
            .expect("a C compiler");
        let told = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{told}");
        let made = std::fs::read(&object).expect("an object");
        std::fs::remove_dir_all(&folder).expect("an empty place");
        let mark = mark.map(u32::to_le_bytes).concat();
        let at = made.windows(16).position(|w| w == mark).expect("the mark") + 16;
        let right = made[at..].as_chunks::<4>().0.iter();
        let right = right.map(|w| u32::from_le_bytes(*w));
        let mut wrong = Vec::new();
        for ((own, text), right) in all.iter().zip(right) {
            if *own != right {
                wrong.push(format!(
                    "{text}: {own:#010x}, the assembler has {right:#010x}"
                ));
            }
        }
        assert!(all.len() > 33000, "{}", all.len());
        assert!(
            wrong.is_empty(),
            "{} of {}\n{}",
            wrong.len(),
            all.len(),
            wrong.join("\n")
        );
    }
}
