use std::collections::VecDeque;
use std::slice::from_raw_parts;

const BLOCK: usize = 65_536;
const STEPS: usize = 196_608;

#[repr(C)]
#[derive(Default)]
struct Region {
    data: *mut u64,
    bytes: usize,
}

extern "C" {
    fn pel_mapqueue(q: *mut Region, requested: usize, arg: usize) -> usize;
    fn pel_mapoffer(q: *mut Region, requested: usize, value: u64) -> usize;
    fn pel_mappoll(q: *mut Region, requested: usize, arg: usize) -> usize;
}

impl Region {
    fn words(&self) -> &[u64] {
        assert!(self.bytes >= BLOCK && self.bytes % BLOCK == 0 && !self.data.is_null());
        unsafe { from_raw_parts(self.data, self.bytes / 8) }
    }

    fn check(&self, model: &VecDeque<u64>, last: u64, all: bool) {
        let cells = self.words();
        let capacity = cells.len() - 4;
        let head = cells[0] as usize;
        assert!(head < capacity);
        assert_eq!(cells[1] as usize, model.len());
        assert_eq!(cells[2] as usize, capacity);
        assert_eq!(cells[3], last);
        if all {
            for (i, &value) in model.iter().enumerate() {
                assert_eq!(cells[4 + (head + i) % capacity], value);
            }
        }
    }
}

fn main() {
    let mut q = Region::default();
    let mut model = VecDeque::new();
    let mut seed = 0x1a75d30b4e216c7du64;
    let mut last = 0;
    let (mut pushed, mut rejected, mut popped, mut empty, mut peak) = (0, 0, 0, 0, 0);
    for i in 0..STEPS {
        if i % 65_536 == 0 {
            let requested = q.bytes + 1;
            assert_eq!(unsafe { pel_mapqueue(&mut q, requested, 0) }, 1);
            assert_eq!(q.bytes, (1 + i / 65_536) * BLOCK);
            q.check(&model, last, true);
        }
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        if seed >> 60 >= 6 {
            let value = if i % 1024 == 0 { u64::MAX } else { seed };
            let ok = model.len() < q.bytes / 8 - 4;
            assert_eq!(unsafe { pel_mapoffer(&mut q, 1, value) }, usize::from(ok));
            if ok {
                model.push_back(value);
                pushed += 1;
                peak = peak.max(model.len());
            } else {
                rejected += 1;
            }
        } else {
            let value = model.pop_front();
            assert_eq!(unsafe { pel_mappoll(&mut q, 1, 0) }, usize::from(value.is_some()));
            if let Some(x) = value {
                last = x;
                popped += 1;
            } else {
                empty += 1;
            }
        }
        q.check(&model, last, i % 251 == 0);
    }
    let remaining = model.len();
    while let Some(x) = model.pop_front() {
        assert_eq!(unsafe { pel_mappoll(&mut q, 1, 0) }, 1);
        assert_eq!(q.words()[3], x);
    }
    assert_eq!(unsafe { pel_mappoll(&mut q, 1, 0) }, 0);
    assert_eq!(unsafe { pel_mapqueue(&mut q, 0, 0) }, 0);
    assert!(q.data.is_null() && q.bytes == 0);
    println!("{STEPS} {pushed} {rejected} {popped} {empty} {peak} {remaining}");
}
