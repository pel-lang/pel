import subprocess, sys, time, os
n = (1 << 20) - 16
data = bytes(range(32)) + bytes(12) + (1).to_bytes(4, 'little') + os.urandom(n - 48)
def run(b, d, k):
    best = 1e9
    for _ in range(k):
        t = time.perf_counter()
        out = subprocess.run([b], input=d, capture_output=True).stdout
        best = min(best, time.perf_counter() - t)
    return best, out
rate = []
for b in sys.argv[1:]:
    full, out = run(b, data, 41)
    base, _ = run(b, data[:47], 41)
    mb = (n - 48) / 1e6
    rate.append(mb / (full - base))
    print(f'{b}: {len(out)} bytes, {full*1000:.1f} ms ({base*1000:.1f} ms start), {mb/(full-base):.1f} MB/s')
if len(rate) == 2:
    print(f'ratio {rate[1]/rate[0]:.2f}')
a = subprocess.run([sys.argv[1]], input=data, capture_output=True).stdout
b = subprocess.run([sys.argv[2]], input=data, capture_output=True).stdout
print('same output' if a == b else 'DIFFERENT output')
