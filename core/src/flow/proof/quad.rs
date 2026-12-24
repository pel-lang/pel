use super::{place, Simulation, Writer, TRY};
use crate::arm::{Reg, Trio, Vector, HIGH, SLOT};
use crate::contract::address;
use crate::flow::{plain, Node, Term};
use crate::model::Size;

pub(super) const RULES: &str = include_str!("../../../proof/quads.thy");

const HALF: u64 = 1 << 32;

fn halves(all: &[String; 4]) -> [String; 2] {
    let half = |a: &str, b: &str| format!("({a} + {HALF} * {b})");
    [half(&all[0], &all[1]), half(&all[2], &all[3])]
}

impl Writer<'_> {
    fn parts(&self, x: Term) -> Result<[String; 4], String> {
        let all = self.flow.quads.get(&x).ok_or("missing lanes")?;
        Ok(all.map(|x| self.flow.show(x, &plain)))
    }

    fn lookup(&self, m: &Simulation) -> String {
        let rules = m.rules();
        let plain = format!("rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}]");
        format!("{{ assumption | {{ {plain} >> {{ assumption | arith }} }} | {{ simp [UPDATE_def{rules}] >> arith }} }}")
    }

    fn settled(&mut self, m: &mut Simulation, i: usize, d: Reg, all: &[String; 4]) {
        for (j, x) in all.iter().enumerate() {
            self.line(format!(
                "have lane{i}n{j} \"{x} < {HALF}\" {{ assumption | arith }}"
            ));
            m.rooms.push(format!("lane{i}n{j}"));
        }
        let [low, high] = halves(all);
        m.write(d, low);
        let far = usize::from(d + HIGH - SLOT);
        m.regs[far] = high;
        m.held[far] = true;
    }

    pub(super) fn quad(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        op: Vector,
    ) -> Result<(), String> {
        let x = *m.quads.get(&i).ok_or("missing vector")?;
        if let Vector::Put(d, n, r) = op {
            return self.placed(m, i, at, x, [d, n, r]);
        }
        let all = self.parts(x)?;
        match op {
            Vector::Reach(d, n, r) => {
                self.reached(m, i, at, x, [d, n, r], &all)?;
                self.settled(m, i, d, &all);
                Ok(())
            }
            Vector::Three(Trio::Add, Size::Word, d, n, r) => {
                let Node::Lane(_, _, [a, b, _]) = self.flow.node(x) else {
                    return Err("missing sum of vectors".into());
                };
                let (a, b) = (self.parts(a)?, self.parts(b)?);
                let read = self.lookup(m);
                let v = |r: Reg| r - SLOT;
                let mut args = vec![v(d).to_string(), v(n).to_string(), v(r).to_string()];
                args.extend(a.iter().chain(&b).cloned());
                args.push(place(at + 4));
                let args = args.iter().map(|x| format!(" \"{x}\"")).collect::<String>();
                let small = " { assumption | arith }".repeat(8);
                let mut parts = Vec::new();
                for j in 0..4 {
                    self.line(format!(
                        "have part{i}n{j} \"MOD ({} + {}) {HALF} = {}\" {{ arith }}",
                        a[j], b[j], all[j]
                    ));
                    parts.push(format!("part{i}n{j}"));
                }
                self.line(format!("apply quad_sum_step{args} {{ assumption }} {{ apply wadd_small >> arith }} {read} {read} {read} {read}{small}\n  rewrite [{}]", parts.join(", ")));
                self.settled(m, i, d, &all);
                Ok(())
            }
            _ => Err("this vector instruction has no proof yet".into()),
        }
    }

    fn window(
        &mut self,
        m: &Simulation,
        i: usize,
        [n, r]: [Reg; 2],
        right: &str,
    ) -> Result<String, String> {
        let region = self.region(&m.read(n))?;
        let (base, len) = (region.0, self.law.signature.room(region));
        let k = m.read(r);
        let first = address(base, &k);
        let window = match k == "0" {
            true => "apply quad_first",
            false => "apply access_window",
        };
        self.line(format!("have fits{i} \"{k} + 16 <= {len}\" {TRY}\n  have addr{i} \"WADD (r {base}) {k} = r {base} + {k}\" {{ apply at_offset \"r {base}\" \"{len}\" \"h\" >> {{ assumption | arith }} }}\n  have end{i} \"r {base} + {len} < WORD\" {{ apply span_end \"r {base}\" \"{len}\" \"h\"; assumption }}\n  have edge{i} \"{first} + 16 < WORD\" {{ arith }}\n  have allow{i} \"permits {right} {first} 16\" {{ {window} \"{right}\" \"r {base}\" \"{len}\" >> {{ assumption | arith }} }}\n  have every{i} \"!j. j < 16 ==> {right} ({first} + j)\" {{ have ok \"permits {right} {first} 16\" {{ assumption }}; unfold_at ok [permits_def]; assumption }}"));
        Ok(first)
    }

    fn reached(
        &mut self,
        m: &Simulation,
        i: usize,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
        all: &[String; 4],
    ) -> Result<(), String> {
        let first = self.window(m, i, [n, r], "R")?;
        let region = self.region(&m.read(n))?;
        let (base, len) = (region.0, self.law.signature.room(region));
        let (k, memory, mask) = (m.read(r), m.memory.clone(), self.mask());
        let turn = match k == "0" {
            true => String::new(),
            false => format!(
                "have spot \"{first} + j = r {base} + ({k} + j)\" {{ arith }}; rewrite [spot]; "
            ),
        };
        self.line(format!("have ordinary{i} \"ordinary (r {base}) ({len}) {memory}\" {{ assumption | {{ apply live_span \"{mask}\" \"r {base}\" \"{len}\" \"h\" >> assumption }} }}\n  have bytes{i} \"!j. j < 16 ==> {memory} ({first} + j) < 256\" {{ intro; {turn}apply typed_at \"r {base}\" \"{len}\" >> {{ assumption | arith }} }}"));
        let quads = *self.flow.quads.get(&x).ok_or("missing lanes")?;
        let fixed = !self.law.signature.writes(region);
        let outside = self.law.signature.excludes(region);
        let mut parts = Vec::new();
        for (j, &y) in quads.iter().enumerate() {
            let Node::Load(_, _, index, _) = self.flow.node(y) else {
                return Err("missing part of a read".into());
            };
            let spot = address(base, &self.flow.show(index, &plain));
            let start = if j == 0 {
                first.clone()
            } else {
                format!("({first} + {})", 4 * j)
            };
            if format!("(load 4 {memory} {start})") == all[j] {
                continue;
            }
            let equal = match start == spot {
                true => String::new(),
                false => format!("have spot \"{start} = {spot}\" {{ arith }}; rewrite [spot]; "),
            };
            let kept = match fixed && memory != "h" {
                true => format!("apply live_packed_read \"4\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }}", super::touched(&mask)),
                false => String::new(),
            };
            self.line(format!(
                "have part{i}n{j} \"load 4 {memory} {start} = {}\" {{ {equal}{kept} }}",
                all[j]
            ));
            parts.push(format!("part{i}n{j}"));
        }
        let rules = m.rules();
        self.line(format!("apply quad_load_step \"{}\" \"{n}\" \"{r}\" \"{first}\" \"{}\" {{ assumption }} {{ apply wadd_small >> arith }} {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}, addr{i}] >> arith }} {{ assumption }} {{ assumption }} {{ assumption }}", d - SLOT, place(at + 4)));
        if !parts.is_empty() {
            self.line(format!("rewrite [{}]", parts.join(", ")));
        }
        Ok(())
    }

    fn placed(
        &mut self,
        m: &mut Simulation,
        i: usize,
        at: usize,
        x: Term,
        [d, n, r]: [Reg; 3],
    ) -> Result<(), String> {
        let own = self.flow.whole[&x];
        let all = self.parts(own.value)?;
        let first = self.window(m, i, [n, r], "W")?;
        let spots = self.steps(x).into_iter().map(|x| match self.flow.node(x) {
            Node::Store(_, region, index, ..) => address(region.0, &self.flow.show(index, &plain)),
            _ => String::new(),
        });
        let spots = spots.collect::<Vec<_>>();
        let mut moved = Vec::new();
        for (j, spot) in spots.into_iter().enumerate().skip(1) {
            let start = format!("{first} + {}", 4 * j);
            if format!("({start})") != spot && start != spot {
                self.line(format!("have part{i}n{j} \"{start} = {spot}\" {{ arith }}"));
                moved.push(format!("part{i}n{j}"));
            }
        }
        let read = self.lookup(m);
        let rules = m.rules();
        let mut args = vec![(d - SLOT).to_string(), n.to_string(), r.to_string(), first];
        args.extend(all);
        args.push(place(at + 4));
        let args = args.iter().map(|x| format!(" \"{x}\"")).collect::<String>();
        let small = " { assumption | arith }".repeat(4);
        self.line(format!("apply quad_store_step{args} {{ assumption }} {{ apply wadd_small >> arith }} {{ arith }} {{ arith }} {{ rewrite [select_yes, select_no, reflexive, UPDATE_def{rules}, addr{i}] >> arith }} {{ assumption }} {{ assumption }} {read} {read}{small}"));
        if !moved.is_empty() {
            self.line(format!("rewrite [{}]", moved.join(", ")));
        }
        m.memory = self.flow.show(x, &plain);
        Ok(())
    }
}
