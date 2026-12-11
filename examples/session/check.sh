#!/bin/sh
set -e
O=build/session
python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/session/*.pel examples/session/*.peli examples/session/pel.toml $O/
PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I hol/roundtrip.py --quiet examples/session $O/build
python3 -c "
import sys
s = open(sys.argv[1], 'rb').read(); p = open(sys.argv[2], 'rb').read(); e = open(sys.argv[3], 'rb').read()
assert s.endswith(p) and s in e, 'the serving program does not contain the proved bytes'
print('the serving program is', len(s) - len(p), 'bytes of loop and', len(p), 'bytes of main')" $O/build/serve.bin $O/build/program.bin $O/build/session.serve
cc -O2 -o $O/host examples/session/host.c
python3 -I examples/session/session.py $O/host $O/build/program.bin
