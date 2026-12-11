#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
O=build/chacha20
mkdir -p $O
cp examples/chacha20/*.pel examples/chacha20/*.peli examples/chacha20/pel.toml $O/
PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I hol/roundtrip.py --quiet examples/chacha20 $O/build
cc -O2 -o $O/chacha_ref examples/chacha20/chacha_ref.c
python3 -I examples/chacha20/vectors.py $O/build/chacha20
python3 -I examples/chacha20/bench.py $O/build/chacha20 $O/chacha_ref
python3 -I hol/checkall.py --go ./target/release/pel-check --py none --jobs 1 --log build/checkall/chacha20 $O/build/ct
