import struct, subprocess, sys

def rotl(x, k): return ((x << k) | (x >> (32 - k))) & 0xffffffff

def qr(s, a, b, c, d):
    s[a] = (s[a] + s[b]) & 0xffffffff; s[d] = rotl(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & 0xffffffff; s[b] = rotl(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b]) & 0xffffffff; s[d] = rotl(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & 0xffffffff; s[b] = rotl(s[b] ^ s[c], 7)

def block(key, ctr, nonce):
    s = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] + list(struct.unpack('<8I', key)) + [ctr] + list(struct.unpack('<3I', nonce))
    x = s[:]
    for _ in range(10):
        qr(x, 0, 4, 8, 12); qr(x, 1, 5, 9, 13); qr(x, 2, 6, 10, 14); qr(x, 3, 7, 11, 15)
        qr(x, 0, 5, 10, 15); qr(x, 1, 6, 11, 12); qr(x, 2, 7, 8, 13); qr(x, 3, 4, 9, 14)
    return struct.pack('<16I', *[(a + b) & 0xffffffff for a, b in zip(x, s)])

def enc(key, ctr, nonce, msg):
    out = bytearray()
    for i in range(0, len(msg), 64):
        ks = block(key, (ctr + i // 64) & 0xffffffff, nonce)
        out += bytes(a ^ b for a, b in zip(msg[i:i + 64], ks))
    return bytes(out)

key = bytes(range(32))
nonce = bytes.fromhex('000000000000004a00000000')
plain = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
want = bytes.fromhex('6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0bf91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d807ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab77937365af90bbf74a35be6b40b8eedf2785e42874d')
assert enc(key, 1, nonce, plain) == want, 'reference model disagrees with RFC 8439 2.4.2'
assert block(key, 1, bytes.fromhex('000000090000004a00000000'))[:8] == bytes.fromhex('10f1e7e4d13b5915'), 'RFC 8439 2.3.2'

def run(binary, data):
    return subprocess.run([binary], input=data, capture_output=True).stdout

if len(sys.argv) > 1:
    b = sys.argv[1]
    cases = [(key, 1, nonce, plain), (key, 0, nonce, b''), (bytes(32), 0, bytes(12), bytes(64)), (key, 7, nonce, bytes(range(256)) * 5), (bytes([255]) * 32, 4294967294, bytes([255]) * 12, bytes(100)), (key, 4294967295, nonce, bytes(range(200)))]
    import random
    r = random.Random(1)
    for _ in range(40):
        n = r.choice([0, 1, 63, 64, 65, 127, 128, 129, 1000, 4097])
        cases.append((bytes(r.randrange(256) for _ in range(32)), r.randrange(1 << 20), bytes(r.randrange(256) for _ in range(12)), bytes(r.randrange(256) for _ in range(n))))
    bad = 0
    for k, c, nn, m in cases:
        got = run(b, k + nn + struct.pack('<I', c) + m)
        if got != enc(k, c, nn, m):
            bad += 1
    print(f'{len(cases)} cases, {bad} differences (RFC 8439 2.4.2 vector included)')
    sys.exit(1 if bad else 0)
print('reference model matches RFC 8439 vectors')
