use std::ptr::null_mut;
use std::slice::from_raw_parts;

const BLOCK: usize = 65536;

#[repr(C)]
#[derive(Default)]
struct Region {
    data: *mut u64,
    bytes: usize,
}

extern "C" {
    fn pel_mapspan(r: *mut Region, requested: usize, count: usize) -> usize;
    fn pel_unspan(r: *mut Region, requested: usize, id: usize) -> usize;
    fn pel_heapmap(r: *mut Region, requested: usize, count: usize) -> usize;
    fn pel_dropmap(r: *mut Region, requested: usize, id: usize) -> usize;
    fn pel_mapped(r: *mut Region, requested: usize, count: usize) -> usize;
    fn pel_retireid(r: *mut Region, requested: usize, id: usize) -> usize;
    fn pel_wordregion(r: *mut Region, requested: usize, arg: usize) -> usize;
}

impl Region {
    fn check_pair(&self, tags: &[u64], values: &[u64]) {
        assert_eq!(self.bytes, tags.len() * 16);
        assert_eq!(tags.len(), values.len());
        assert_ne!(self.data, null_mut());
        assert_eq!(self.data as usize % 4096, 0);
        let (first, second) = unsafe { from_raw_parts(self.data, self.bytes / 8) }.split_at(tags.len());
        assert_eq!(first, tags);
        assert_eq!(second, values);
    }

    fn check(&self, words: &[u64]) {
        assert_eq!(self.bytes, words.len() * 8);
        assert_ne!(self.data, null_mut());
        assert_eq!(self.data as usize % 4096, 0);
        assert_eq!(unsafe { from_raw_parts(self.data, words.len()) }, words);
    }
}

fn random(seed: &mut usize) -> usize {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn fit(words: &[u64], count: usize) -> usize {
    if count == 0 || count >= words.len() { return 0; }
    let mut free = 0;
    for (i, &v) in words.iter().enumerate().skip(1) {
        free = if v == 0 { free + 1 } else { 0 };
        if free == count { return i + 1 - count; }
    }
    0
}

fn main() {
    let mut paired = Region::default();
    let mut tags = Region::default();
    let mut data = Region::default();
    let mut state = Vec::new();
    let mut values = Vec::new();
    let mut active = Vec::new();
    let mut dead = vec![0usize];
    let mut seed = 0x43698cde0a9b1627;
    let mut fragmented = 0;
    let mut failures = 0;
    let mut reclaimed = 0;
    let mut max_live = 0;
    let mut live = 0;
    for step in 0..2048 {
        let request = (step / 512) * BLOCK + 1 + random(&mut seed) % BLOCK;
        let len = request.div_ceil(BLOCK) * (BLOCK / 8);
        let old = state.len();
        state.resize(len, 0);
        values.resize(len, 0);
        let stamp = random(&mut seed);
        assert_eq!(unsafe { pel_wordregion(&mut data, request, stamp) }, len);
        let paired_request = len * 16;
        if step % 17 == 0 && old != 0 {
            let id = dead[random(&mut seed) % dead.len()];
            assert_eq!(unsafe { pel_retireid(&mut tags, request, id) }, 0);
            assert_eq!(unsafe { pel_dropmap(&mut paired, paired_request, id) }, 0);
        } else if !active.is_empty() && random(&mut seed) % 5 < 2 {
            let k = random(&mut seed) % active.len();
            let (p, id, count) = active.swap_remove(k);
            assert_eq!(unsafe { pel_retireid(&mut tags, request, id) }, p);
            assert_eq!(unsafe { pel_dropmap(&mut paired, paired_request, id) }, p);
            state[p..p + count].fill(0);
            live -= count;
            reclaimed += count;
            dead.push(id);
        } else {
            let count = match step % 61 {
                0 => usize::MAX,
                1 => 0,
                _ => 1 + random(&mut seed) % 997,
            };
            let p = fit(&state, count);
            assert_eq!(unsafe { pel_mapped(&mut tags, request, count) }, p);
            assert_eq!(unsafe { pel_heapmap(&mut paired, paired_request, count) }, p);
            if p == 0 {
                failures += 1;
                if count > 0 && count <= len - 1 - live { fragmented += 1; }
            } else {
                state[0] += 1;
                let generation = state[0];
                state[p..p + count].fill(generation);
                active.push((p, generation as usize, count));
                live += count;
                max_live = max_live.max(live);
                let value = random(&mut seed) as u64;
                values[p..p + count].fill(value);
                assert_eq!(paired.bytes, paired_request);
                assert!(!paired.data.is_null());
                unsafe {
                    std::slice::from_raw_parts_mut(data.data.add(p), count).fill(value);
                    std::slice::from_raw_parts_mut(paired.data.add(len + p), count).fill(value);
                }
            }
        }
        paired.check_pair(&state, &values);
        unsafe { *paired.data.add(len) = stamp as u64; }
        values[0] = stamp as u64;
        tags.check(&state);
        data.check(&values);
    }
    for (p, id, count) in active {
        assert_eq!(unsafe { pel_retireid(&mut tags, 1, id) }, p);
        assert_eq!(unsafe { pel_dropmap(&mut paired, 1, id) }, p);
        state[p..p + count].fill(0);
        reclaimed += count;
        live -= count;
    }
    tags.check(&state);
    assert_eq!(live, 0);
    assert!(state[1..].iter().all(|&x| x == 0));
    paired.check_pair(&state, &values);
    let released = tags.bytes + data.bytes;
    assert_eq!(paired.bytes, released);
    assert_eq!(unsafe { pel_heapmap(&mut paired, 0, 0) }, 0);
    assert!(paired.data.is_null() && paired.bytes == 0);
    assert_eq!(unsafe { pel_mapped(&mut tags, 0, 0) }, 0);
    assert_eq!(unsafe { pel_wordregion(&mut data, 0, 0) }, 0);
    assert!(tags.data.is_null() && data.data.is_null() && tags.bytes == 0 && data.bytes == 0);
    println!("2048 {failures} {fragmented} {max_live} {reclaimed} {released} {released}");
    exercise_spans();
}

fn exercise_spans() {
    let mut region = Region::default();
    let mut tags = Vec::new();
    let mut words = Vec::new();
    let mut slots = [None; 96];
    let mut seed = 0x927aab12345f64ac;
    let mut failures = 0;
    let mut fragmented = 0;
    let mut live = 0;
    let mut charged = 0;
    let mut peak = 0;
    let mut padding = 0;
    let mut retired = 0;
    for step in 0..4096 {
        let request = (step / 512) * BLOCK + 1 + random(&mut seed) % BLOCK;
        let bytes = request.div_ceil(BLOCK) * BLOCK;
        let n = (bytes / 576) * 8;
        tags.resize(n, 0u64);
        words.resize(n * 8, 0u64);
        let slot = random(&mut seed) % slots.len();
        let size = match step % 79 {
            0 => usize::MAX,
            1 => 0,
            _ => 1 + random(&mut seed) % 2051,
        };
        let marker = random(&mut seed) as u64;
        if let Some((p, id, count, units)) = slots[slot].take() {
            assert_eq!(unsafe { pel_unspan(&mut region, request, id) }, p);
            tags[p..p+units].fill(0);
            live -= count;
            charged -= units;
            retired += count;
            if step % 7 == 0 {
                assert_eq!(unsafe { pel_unspan(&mut region, 1, id) }, 0);
            }
        } else {
            let units = size.div_ceil(8);
            let p = fit(&tags, units);
            assert_eq!(unsafe { pel_mapspan(&mut region, request, size) }, p);
            if p == 0 {
                failures += 1;
                if units > 0 && units <= n - 1 - charged { fragmented += 1; }
            } else {
                tags[0] += 1;
                let id = tags[0];
                tags[p..p+units].fill(id);
                slots[slot] = Some((p, id as usize, size, units));
                live += size;
                charged += units;
                peak = peak.max(live);
                padding = padding.max(charged * 8 - live);
                let start = (p - 1) * 8;
                words[start..start+size].fill(marker);
                assert_eq!(region.bytes, bytes);
                assert!(!region.data.is_null());
                let dst = unsafe { region.data.add(n + start) };
                assert_eq!(dst as usize % 64, 0);
                unsafe { std::slice::from_raw_parts_mut(dst, size).fill(marker); }
            }
        }
        assert_eq!(region.bytes, bytes);
        assert!(!region.data.is_null());
        let buf = unsafe { from_raw_parts(region.data, region.bytes / 8) };
        assert_eq!(tags, buf[..n]);
        assert_eq!(words, buf[n..n*9]);
    }
    let released = region.bytes;
    for (p, id, count, units) in slots.into_iter().flatten() {
        assert_eq!(unsafe { pel_unspan(&mut region, 1, id) }, p);
        tags[p..p+units].fill(0);
        retired += count;
        live -= count;
        charged -= units;
    }
    assert_eq!((live, charged), (0, 0));
    assert!(tags[1..].iter().all(|&id| id == 0));
    let n = tags.len();
    let buf = unsafe { from_raw_parts(region.data, region.bytes / 8) };
    assert_eq!(tags, buf[..n]);
    assert_eq!(words, buf[n..n*9]);
    assert_eq!(unsafe { pel_unspan(&mut region, 0, 0) }, 0);
    assert!(region.data.is_null() && region.bytes == 0);
    println!("4096 {failures} {fragmented} {peak} {padding} {retired} {released} {}", tags[0]);
}
