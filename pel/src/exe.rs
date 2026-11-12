const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for chunk in msg.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut v = h;
        for i in 0..64 {
            let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
            let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
            let t1 = v[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
            let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            let t2 = s0.wrapping_add(maj);
            v = [t1.wrapping_add(t2), v[0], v[1], v[2], v[3].wrapping_add(t1), v[4], v[5], v[6]];
        }
        for i in 0..8 {
            h[i] = h[i].wrapping_add(v[i]);
        }
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

pub const CAPACITY: u64 = 1 << 20;

#[derive(Clone, Copy)]
enum Op {
    Word(u32),
    Adr(u32, &'static str),
    Cond(u32, &'static str),
    Cbz(u32, &'static str),
    Jump(&'static str),
    Call(&'static str),
}

fn movz(d: u32, imm: u32, hw: u32) -> Op {
    Op::Word(0xd2800000 | hw << 21 | imm << 5 | d)
}

fn add(d: u32, n: u32, m: u32) -> Op {
    Op::Word(0x8b000000 | m << 16 | n << 5 | d)
}

fn sub(d: u32, n: u32, m: u32) -> Op {
    Op::Word(0xcb000000 | m << 16 | n << 5 | d)
}

fn cmp(n: u32, m: u32) -> Op {
    Op::Word(0xeb00001f | m << 16 | n << 5)
}

fn mov(d: u32, m: u32) -> Op {
    Op::Word(0xaa0003e0 | m << 16 | d)
}

const SVC: Op = Op::Word(0xd4001001);

fn start_ops(split: bool) -> Vec<(Option<&'static str>, Op)> {
    let call = match split {
        true => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 20)),
            (None, add(24, 19, 21)),
            (None, mov(2, 24)),
            (None, mov(3, 21)),
        ],
        false => vec![
            (Some("done"), mov(0, 19)),
            (None, mov(1, 21)),
            (None, mov(2, 20)),
            (None, mov(24, 19)),
        ],
    };
    let head = vec![
        (None, Op::Adr(19, "buffer")),
        (None, movz(21, (CAPACITY >> 16) as u32, 1)),
        (None, movz(20, 0, 0)),
        (Some("read"), movz(0, 0, 0)),
        (None, add(1, 19, 20)),
        (None, sub(2, 21, 20)),
        (None, movz(16, 3, 0)),
        (None, SVC),
        (None, Op::Cond(2, "fail")),
        (None, Op::Cbz(0, "done")),
        (None, add(20, 20, 0)),
        (None, cmp(20, 21)),
        (None, Op::Cond(3, "read")),
        (Some("fail"), movz(0, 2, 0)),
        (None, movz(16, 1, 0)),
        (None, SVC),
    ];
    let tail = vec![
        (None, Op::Call("main")),
        (None, mov(22, 0)),
        (None, cmp(22, 21)),
        (None, Op::Cond(8, "fail")),
        (None, movz(23, 0, 0)),
        (Some("write"), cmp(23, 22)),
        (None, Op::Cond(2, "exit")),
        (None, movz(0, 1, 0)),
        (None, add(1, 24, 23)),
        (None, sub(2, 22, 23)),
        (None, movz(16, 4, 0)),
        (None, SVC),
        (None, Op::Cond(2, "fail")),
        (None, add(23, 23, 0)),
        (None, Op::Jump("write")),
        (Some("exit"), movz(0, 0, 0)),
        (None, movz(16, 1, 0)),
        (None, SVC),
    ];
    [head, call, tail].concat()
}

pub fn start_code(buffer: i64, split: bool) -> Result<Vec<u8>, String> {
    let ops = start_ops(split);
    let mut labels = std::collections::HashMap::new();
    for (i, (name, _)) in ops.iter().enumerate() {
        if let Some(n) = name {
            labels.insert(*n, 4 * i as i64);
        }
    }
    labels.insert("main", 4 * ops.len() as i64);
    labels.insert("buffer", buffer);
    let mut out = vec![];
    for (i, (_, op)) in ops.iter().enumerate() {
        let at = 4 * i as i64;
        let to = |l: &str| -> Result<i64, String> { Ok(labels.get(l).ok_or("unknown label")? - at) };
        let word = match *op {
            Op::Word(w) => w,
            Op::Adr(d, l) => {
                let off = to(l)?;
                if off.abs() >= 1 << 20 {
                    return Err("the buffer is too far from the code".into());
                }
                0x10000000 | ((off & 3) as u32) << 29 | (((off >> 2) & 0x7ffff) as u32) << 5 | d
            }
            Op::Cond(c, l) => 0x54000000 | (((to(l)? >> 2) & 0x7ffff) as u32) << 5 | c,
            Op::Cbz(t, l) => 0xb4000000 | (((to(l)? >> 2) & 0x7ffff) as u32) << 5 | t,
            Op::Jump(l) => 0x14000000 | ((to(l)? >> 2) & 0x3ffffff) as u32,
            Op::Call(l) => 0x94000000 | ((to(l)? >> 2) & 0x3ffffff) as u32,
        };
        out.extend_from_slice(&word.to_le_bytes());
    }
    Ok(out)
}

pub fn start_len(split: bool) -> usize {
    4 * start_ops(split).len()
}

fn up(n: u64, to: u64) -> u64 {
    n.div_ceil(to) * to
}

fn pad(v: &mut Vec<u8>, to: usize) {
    v.resize(v.len().div_ceil(to) * to, 0);
}

fn segment(name: &str, vmaddr: u64, vmsize: u64, fileoff: u64, filesize: u64, prot: u32, sects: &[u8], nsects: u32) -> Vec<u8> {
    let mut b = vec![];
    let mut n = [0u8; 16];
    n[..name.len()].copy_from_slice(name.as_bytes());
    b.extend_from_slice(&0x19u32.to_le_bytes());
    b.extend_from_slice(&((72 + sects.len()) as u32).to_le_bytes());
    b.extend_from_slice(&n);
    for v in [vmaddr, vmsize, fileoff, filesize] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    for v in [prot, prot, nsects, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b.extend_from_slice(sects);
    b
}

fn section(name: &str, seg: &str, addr: u64, size: u64, off: u32) -> Vec<u8> {
    let mut b = vec![];
    for s in [name, seg] {
        let mut n = [0u8; 16];
        n[..s.len()].copy_from_slice(s.as_bytes());
        b.extend_from_slice(&n);
    }
    b.extend_from_slice(&addr.to_le_bytes());
    b.extend_from_slice(&size.to_le_bytes());
    for v in [off, 2, 0, 0, 0x80000400, 0, 0, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    b
}

fn words(v: &[u32]) -> Vec<u8> {
    v.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn padded(cmd: u32, head: &[u32], text: &str) -> Vec<u8> {
    let mut b = words(&[cmd, 0]);
    b.extend(words(head));
    b.extend_from_slice(text.as_bytes());
    b.push(0);
    pad(&mut b, 8);
    let n = b.len() as u32;
    b[4..8].copy_from_slice(&n.to_le_bytes());
    b
}

const BASE: u64 = 0x100000000;
const PAGE: u64 = 0x4000;
const TEXT: u64 = 0x1000;

fn signature(file: &[u8], exec_limit: u64) -> Vec<u8> {
    let ident = b"pel\0";
    let pages: Vec<[u8; 32]> = file.chunks(4096).map(sha256).collect();
    let hash_offset = 88 + ident.len() as u32;
    let cd_len = hash_offset + 32 * pages.len() as u32;
    let mut cd = vec![];
    for v in [0xfade0c02u32, cd_len, 0x20400, 0x2, hash_offset, 88, 0, pages.len() as u32, file.len() as u32] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    cd.extend_from_slice(&[32, 2, 0, 12]);
    for v in [0u32, 0, 0, 0] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    for v in [0u64, 0, exec_limit, 1] {
        cd.extend_from_slice(&v.to_be_bytes());
    }
    cd.extend_from_slice(ident);
    for p in &pages {
        cd.extend_from_slice(p);
    }
    let mut blob = vec![];
    for v in [0xfade0cc0u32, 20 + cd.len() as u32, 1, 0, 20] {
        blob.extend_from_slice(&v.to_be_bytes());
    }
    blob.extend(cd);
    blob
}

pub fn executable(main: &[u8], split: bool) -> Result<Vec<u8>, String> {
    let code_len = (start_len(split) + main.len()) as u64;
    let text_size = up(TEXT + code_len, PAGE);
    let data_addr = BASE + text_size;
    let data_size = up(if split { 2 * CAPACITY } else { CAPACITY }, PAGE);
    let link_addr = data_addr + data_size;
    let link_off = text_size;
    let mut code = start_code((data_addr - (BASE + TEXT)) as i64, split)?;
    code.extend_from_slice(main);
    let pages = (link_off as usize).div_ceil(4096);
    let sig_len = 20 + 88 + 4 + 32 * pages;
    let link_size = up(sig_len as u64, 16);
    let mut cmds: Vec<Vec<u8>> = vec![
        segment("__PAGEZERO", 0, BASE, 0, 0, 0, &[], 0),
        segment("__TEXT", BASE, text_size, 0, text_size, 5, &section("__text", "__TEXT", BASE + TEXT, code_len, TEXT as u32), 1),
        segment("__DATA", data_addr, data_size, 0, 0, 3, &[], 0),
        segment("__LINKEDIT", link_addr, up(link_size, PAGE), link_off, link_size, 1, &[], 0),
        padded(0xe, &[12], "/usr/lib/dyld"),
        {
            let mut b = words(&[0x80000028, 24]);
            b.extend_from_slice(&TEXT.to_le_bytes());
            b.extend_from_slice(&0u64.to_le_bytes());
            b
        },
        padded(0xc, &[24, 2, 0x050c0000, 0x10000], "/usr/lib/libSystem.B.dylib"),
        words(&[0x2, 24, 0, 0, 0, 0]),
        {
            let mut b = words(&[0xb, 80]);
            b.resize(80, 0);
            b
        },
        words(&[0x32, 24, 1, 0x000e0000, 0x000e0000, 0]),
        words(&[0x1d, 16, link_off as u32, sig_len as u32]),
    ];
    let body: Vec<u8> = cmds.drain(..).flatten().collect();
    let mut file = words(&[0xfeedfacf, 0x0100000c, 0, 2, 11, body.len() as u32, 0x1 | 0x4 | 0x80 | 0x200000, 0]);
    file.extend(body);
    if file.len() as u64 > TEXT {
        return Err("the load commands do not fit".into());
    }
    file.resize(TEXT as usize, 0);
    file.extend(code);
    file.resize(link_off as usize, 0);
    let sig = signature(&file, text_size);
    if sig.len() != sig_len {
        return Err("signature size changed".into());
    }
    file.extend(sig);
    file.resize((link_off + link_size) as usize, 0);
    Ok(file)
}
