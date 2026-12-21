include!(env!("PEL_BINDINGS"));

const ROWS: usize = 24;
const BLOCKS: usize = 61;
const N: usize = BLOCKS + 1;
type Record = [u64; 3];

fn random(x: &mut usize) -> usize {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

fn placement(tags: &[u64], id: u64, blocks: usize) -> usize {
    if blocks == 0 || blocks > BLOCKS { return 0; }
    (1..=N - blocks).find(|&i| tags[i..i + blocks].iter().all(|&v| v == 0 || v == id)).unwrap_or(0)
}

type Save<T> = unsafe extern "C" fn(*mut u64, usize, *mut u64, usize, *mut T, usize, *const T, usize) -> usize;
type Load<T> = unsafe extern "C" fn(*const u64, usize, *const u64, usize, *const T, usize, *mut T, usize) -> usize;
type Take<T> = unsafe extern "C" fn(*mut u64, usize, *mut u64, usize, *const T, usize, *mut T, usize) -> usize;
type Shift = unsafe extern "C" fn(*mut u64, usize, *mut u64, usize, usize, usize) -> usize;
type Erase = unsafe extern "C" fn(*mut u64, usize, *mut u64, usize) -> usize;

fn exercise<T: Copy + Default + Eq + std::fmt::Debug>(
    save: Save<T>, load: Load<T>, take: Take<T>, shift: Shift, erase: Erase, from: fn(usize) -> T
) {
    let width = 64 / std::mem::size_of::<T>();
    let mut seed = 0x57b7296514ce0f21;
    let mut tags = [0u64; N];
    let mut book = [[0u64; 3]; ROWS];
    let mut data = vec![T::default(); width * BLOCKS];
    let mut model: [Option<(usize, u64, Vec<T>)>; ROWS] = std::array::from_fn(|_| None);
    let mut reference = data.clone();
    let mut last = 0u64;
    let mut stale = Vec::<Record>::new();
    let mut hits = [0usize; 10];
    for step in 0..32768 {
        let i = random(&mut seed) % ROWS;
        let action = random(&mut seed) % 10;
        let n = random(&mut seed) % (width * 7 + 2);
        let old = book[i];
        let row = book[i].as_mut_ptr();
        let heap = tags.as_mut_ptr();
        let cap = data.len();
        if action < 5 {
            let src = (0..n).map(|_| from(random(&mut seed))).collect::<Vec<_>>();
            let p = placement(&tags, old[2], n.div_ceil(width));
            assert_eq!(unsafe { save(row, 3, heap, N, data.as_mut_ptr(), cap, src.as_ptr(), n) }, p);
            if p == 0 {
                hits[0] += 1;
            } else {
                hits[if old[0] == 0 { 1 } else if old[0] == p as u64 { 2 } else { 3 }] += 1;
                last += 1;
                let start = (p - 1) * width;
                reference[start..start+n].copy_from_slice(&src);
                model[i] = Some((p, last, src));
            }
        } else if action < 8 {
            let mut buf = vec![from(random(&mut seed)); width * 8];
            let mut expected = buf.clone();
            let len = if let Some((_, _, ref src)) = model[i] {
                if src.len() <= n {
                    expected[..src.len()].copy_from_slice(src);
                    src.len()
                } else { 0 }
            } else { 0 };
            let result = if action == 7 {
                let k = unsafe { take(row, 3, heap, N, data.as_ptr(), cap, buf.as_mut_ptr(), n) };
                if len != 0 { model[i] = None; }
                hits[4 + usize::from(len != 0)] += 1;
                k
            } else {
                hits[6] += 1;
                unsafe { load(row, 3, heap, N, data.as_ptr(), cap, buf.as_mut_ptr(), n) }
            };
            assert_eq!((result, buf), (len, expected));
        } else if action == 8 {
            let expected = usize::from(model[i].take().is_some());
            assert_eq!(unsafe { erase(row, 3, heap, N) }, expected);
            hits[7] += expected;
        } else {
            let j = (i + 1 + random(&mut seed) % (ROWS - 1)) % ROWS;
            let expected = if model[j].is_some() { 1 } else if model[i].is_none() { 2 } else { 0 };
            assert_eq!(unsafe { shift(book.as_mut_ptr().cast(), 3 * ROWS, heap, N, i * 3, j * 3) }, expected);
            if expected == 0 {
                let (p, _, values) = model[i].take().unwrap();
                last += 1;
                model[j] = Some((p, last, values));
            }
            hits[8 + usize::from(expected == 0)] += 1;
        }
        if old[2] != 0 && old != book[i] { stale.push(old); }
        if !stale.is_empty() && step % 7 == 0 {
            let mut slot = stale[random(&mut seed) % stale.len()];
            let before = slot;
            let mut buf = vec![from(719); width * 8];
            let copy = buf.clone();
            assert_eq!(unsafe { save(slot.as_mut_ptr(), 3, heap, N, data.as_mut_ptr(), cap, buf.as_ptr(), n) }, 0);
            assert_eq!(unsafe { take(slot.as_mut_ptr(), 3, heap, N, data.as_ptr(), cap, buf.as_mut_ptr(), buf.len()) }, 0);
            assert_eq!(unsafe { erase(slot.as_mut_ptr(), 3, heap, N) }, 0);
            assert_eq!((slot, buf), (before, copy));
        }
        let mut check = [0u64; N];
        check[0] = last;
        for (index, entry) in model.iter().enumerate() {
            let rec = if let Some((p, id, values)) = entry {
                let cells = &mut check[*p..*p + values.len().div_ceil(width)];
                assert!(cells.iter().all(|&v| v == 0));
                cells.fill(*id);
                [*p as u64, values.len() as u64, *id]
            } else { [0; 3] };
            assert_eq!(rec, book[index]);
        }
        assert_eq!(check, tags);
        assert_eq!(reference, data);
    }
    assert!(hits.iter().all(|&n| n > 100), "{hits:?}");
    for row in &mut book {
        let used = row[0] != 0;
        assert_eq!(unsafe { erase(row.as_mut_ptr(), 3, tags.as_mut_ptr(), N) }, usize::from(used));
        assert_eq!(*row, [0; 3]);
    }
    assert!(tags[1..].iter().all(|&x| x == 0));
}

fn main() {
    exercise(bloblib_save8, bloblib_load8, bloblib_take8, bloblib_shift8, bloblib_erase8, |v| v as u8);
    exercise(bloblib_save64, bloblib_load64, bloblib_take64, bloblib_shift64, bloblib_erase64, |v| v as u64);
}
