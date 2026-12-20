include!(env!("PEL_BINDINGS"));
use std::collections::VecDeque;

macro_rules! exercise {
    ($elem:ty, $offer:ident, $poll:ident, $grow:ident, $drain:ident) => {{
        let mut seed = 0x4afe08f1d73cc45busize;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut seen = [0usize; 8];
        for epoch in 0..128 {
            let mut cap = epoch % 17;
            let mut oracle = VecDeque::<$elem>::new();
            let mut state = [0u64; 2];
            let mut memory = [0 as $elem; 259];
            for slot in &mut memory {
                *slot = next() as $elem;
            }
            let mut head = 0;
            for step in 0..512 {
                let data = unsafe { memory.as_mut_ptr().add(1) };
                let prev = memory;
                let mut expected = prev;
                let meta = state.as_mut_ptr();
                let value = match step % 11 {
                    0 => <$elem>::MAX,
                    1 => 0,
                    _ => next() as $elem,
                };
                let op = if step % 61 == 60 { 10 } else { next() % 10 };
                unsafe {
                    match op {
                        0..=5 => {
                            let ok = oracle.len() < cap;
                            let inserted = $offer(meta, 2, data, cap, value as usize);
                            assert_eq!(inserted, usize::from(ok));
                            if ok {
                                expected[1 + (head + oracle.len()) % cap] = value;
                                oracle.push_back(value);
                            }
                            seen[usize::from(ok)] += 1;
                        }
                        6..=8 => {
                            let mut item = value;
                            let removed = $poll(meta, 2, data, cap, &mut item, 1);
                            let ideal = oracle.pop_front();
                            assert_eq!(removed, usize::from(ideal.is_some()));
                            assert_eq!(item, ideal.unwrap_or(value));
                            if ideal.is_some() {
                                head = (head + 1) % cap;
                            }
                            seen[2 + removed] += 1;
                        }
                        9 => {
                            let limit = next() % 27;
                            let mut dst = [value; 29];
                            let mut want = dst;
                            let n = limit.min(oracle.len()).min(cap - head);
                            let copied = $drain(meta, 2, data, cap, dst.as_mut_ptr().add(1), limit);
                            assert_eq!(copied, n);
                            for out in &mut want[1..1 + n] {
                                *out = oracle.pop_front().unwrap();
                            }
                            assert_eq!(dst, want);
                            if n > 0 {
                                head = (head + n) % cap;
                            }
                            seen[4 + usize::from(n > 0)] += 1;
                        }
                        _ => {
                            let new_cap = (cap + next() % 14).min(257);
                            let wrapped = head + oracle.len() > cap;
                            assert_eq!($grow(meta, 2, data, new_cap, cap), new_cap);
                            if wrapped {
                                let offset = new_cap - cap;
                                expected.copy_within(1 + head..1 + cap, 1 + head + offset);
                                head += offset;
                            }
                            seen[6 + usize::from(wrapped && new_cap > cap)] += 1;
                            cap = new_cap;
                        }
                    }
                }
                assert_eq!(state, [head as u64, oracle.len() as u64]);
                assert_eq!(memory, expected);
                for (i, item) in oracle.iter().enumerate() {
                    assert_eq!(*item, memory[1 + (head + i) % cap]);
                }
            }
        }
        assert!(seen.into_iter().all(|n| n > 0));
    }};
}

fn main() {
    exercise!(u8, fifo_offer8, fifo_poll8, fifo_expand8, fifo_drain8);
    exercise!(u64, fifo_offer64, fifo_poll64, fifo_expand64, fifo_drain64);
}
