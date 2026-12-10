import os, random, struct, subprocess, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'chacha20'))
sys.argv, args = sys.argv[:1], sys.argv[1:]
from vectors import enc

p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE)

def ask(req):
    p.stdin.write(struct.pack('<I', len(req)) + req)
    p.stdin.flush()
    n = struct.unpack('<I', p.stdout.read(4))[0]
    return p.stdout.read(n)

r = random.Random(7)
key, nonce, ctr = bytes(32), bytes(12), 0
rounds = bad = 0
for i in range(400):
    k = r.randrange(10)
    if k == 0:
        key, nonce, ctr = bytes(r.randrange(256) for _ in range(32)), bytes(r.randrange(256) for _ in range(12)), 0
        got, want = ask(b'\0' + key + nonce), b''
    elif k == 1:
        got, want = ask(bytes([r.randrange(2, 256)]) + bytes(r.randrange(60))), b''
    elif k == 2:
        got, want = ask(b'\0' + bytes(r.choice([0, 1, 43, 45, 46]))), b''
    else:
        m = bytes(r.randrange(256) for _ in range(r.choice([0, 1, 63, 64, 65, 127, 128, 129, 1000, 4097])))
        got, want = ask(b'\1' + m), enc(key, ctr, nonce, m)
        ctr = (ctr + (len(m) + 63) // 64) & 0xffffffff
    rounds += 1
    bad += got != want
p.stdin.close()
p.wait()
print(f'{rounds} requests in one session, {bad} differences')
sys.exit(1 if bad else 0)
