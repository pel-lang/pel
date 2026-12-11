import re
import sys


def main():
    path, size = sys.argv[1], int(sys.argv[2])
    text = open(path).read()
    parts = re.split(r'(?=^theorem )', text, flags=re.M)
    head = ''.join(p for p in parts if not p.startswith('theorem cpu_'))
    rest = [p for p in parts if p.startswith('theorem cpu_')]
    stem = path[:-4] if path.endswith('.thy') else path
    for k in range(0, len(rest), size):
        name = '%s.%d.thy' % (stem, k // size)
        open(name, 'w').write(head + ''.join(rest[k:k + size]))
        print(name)


if __name__ == '__main__':
    main()
