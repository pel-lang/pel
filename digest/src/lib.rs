#![forbid(unsafe_code)]

pub mod parent;
pub mod reads;
pub mod store;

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

use std::io::Read;

pub struct Hash {
    state: [u32; 8],
    len: u64,
    buf: [u8; 64],
}

impl Hash {
    pub fn new() -> Self {
        let state: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        Hash {
            state,
            len: 0,
            buf: [0; 64],
        }
    }

    pub fn write(&mut self, mut data: &[u8]) {
        let used = self.len as usize % 64;
        self.len += data.len() as u64;
        if used > 0 {
            let fill = (64 - used).min(data.len());
            self.buf[used..used + fill].copy_from_slice(&data[..fill]);
            if used + fill < 64 {
                return;
            }
            compress(&mut self.state, &self.buf);
            data = &data[fill..];
        }
        let mut chunks = data.chunks_exact(64);
        for chunk in &mut chunks {
            compress(&mut self.state, chunk);
        }
        let tail = chunks.remainder();
        self.buf[..tail.len()].copy_from_slice(tail);
    }

    pub fn field(&mut self, data: &[u8]) {
        self.write(&(data.len() as u64).to_be_bytes());
        self.write(data);
    }

    pub fn finish(mut self) -> [u8; 32] {
        let used = self.len as usize % 64;
        self.buf[used] = 0x80;
        self.buf[used + 1..].fill(0);
        if used >= 56 {
            compress(&mut self.state, &self.buf);
            self.buf.fill(0);
        }
        self.buf[56..].copy_from_slice(&self.len.wrapping_mul(8).to_be_bytes());
        compress(&mut self.state, &self.buf);
        let h = self.state;
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
        }
        out
    }
}
fn compress(h: &mut [u32; 8], chunk: &[u8]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            chunk[4 * i],
            chunk[4 * i + 1],
            chunk[4 * i + 2],
            chunk[4 * i + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let mut v = *h;
    for i in 0..64 {
        let s1 = v[4].rotate_right(6) ^ v[4].rotate_right(11) ^ v[4].rotate_right(25);
        let ch = (v[4] & v[5]) ^ (!v[4] & v[6]);
        let t1 = v[7]
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = v[0].rotate_right(2) ^ v[0].rotate_right(13) ^ v[0].rotate_right(22);
        let maj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
        let t2 = s0.wrapping_add(maj);
        v = [
            t1.wrapping_add(t2),
            v[0],
            v[1],
            v[2],
            v[3].wrapping_add(t1),
            v[4],
            v[5],
            v[6],
        ];
    }
    for i in 0..8 {
        h[i] = h[i].wrapping_add(v[i]);
    }
}

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut hash = Hash::new();
    hash.write(data);
    hash.finish()
}

pub fn file(path: &std::path::Path) -> std::io::Result<[u8; 32]> {
    let mut f = std::fs::File::open(path)?;
    let mut buf = [0u8; 65536];
    let mut hash = Hash::new();
    loop {
        match f.read(&mut buf) {
            Ok(0) => return Ok(hash.finish()),
            Ok(n) => hash.write(&buf[..n]),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
}

pub fn hex(bytes: &[u8]) -> String {
    const ALPHABET: &[u8] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|v| {
            [
                ALPHABET[(v >> 4) as usize] as char,
                ALPHABET[(v & 15) as usize] as char,
            ]
        })
        .collect()
}

pub fn library(text: &str) -> String {
    hex(&interface(text))
}

pub fn interface(text: &str) -> [u8; 32] {
    let mut lines = text.split_inclusive('\n').peekable();
    let mut header = 0;
    while let Some(line) = lines.next_if(|line| line.starts_with("needs ")) {
        header += line.len();
    }
    let mut start = header;
    while let Some(line) =
        lines.next_if(|line| line.starts_with("read ") || line.starts_with("reads "))
    {
        start += line.len();
    }
    let mut hash = Hash::new();
    hash.write(&text.as_bytes()[..header]);
    hash.write(&text.as_bytes()[start..]);
    hash.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_read_summary_is_private_to_a_library() {
        let plain = "needs a\nneeds b\nta bool\nv x 0\nfact f false 0\n";
        let with = plain.replace("ta bool", "reads 1\nread f g 1\nta bool");
        assert_eq!(hex(&sha256(plain.as_bytes())), library(plain));
        assert_eq!(library(plain), library(&with));
        assert_ne!(library(&with), library(&with.replace("needs a", "needs b")));
        assert_ne!(library(&with), library(&with.replace("v x", "v y")));
        assert_ne!(library(&with), library(&(with.clone() + "read f x 2\n")));
    }

    #[test]
    fn lengths_and_padding() {
        for (bytes, expected) in [
            (
                &b""[..],
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                &b"abc"[..],
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                &b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"[..],
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
        ] {
            assert_eq!(
                sha256(bytes)
                    .iter()
                    .map(|b| format!("{b:02x}"))
                    .collect::<String>(),
                expected
            );
        }
        let data: Vec<u8> = (0..1000).map(|i| i as u8).collect();
        for len in 1..=129 {
            let mut h = Hash::new();
            for chunk in data.chunks(len) {
                h.write(chunk);
            }
            assert_eq!(sha256(&data), h.finish());
        }
        let mut a = Hash::new();
        a.field(b"a");
        a.field(b"bc");
        let mut b = Hash::new();
        b.field(b"ab");
        b.field(b"c");
        assert_ne!(a.finish(), b.finish());
    }
}
