#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
O=build/chacha20_neon
mkdir -p $O
cp examples/chacha20_neon/*.pel examples/chacha20_neon/*.peli examples/chacha20_neon/pel.toml examples/chacha20_neon/core.code examples/chacha20_neon/core.proof examples/chacha20_neon/core.lemmas examples/chacha20_neon/*.labels examples/chacha20_neon/main.*.proof examples/chacha20_neon/xorblk.*.proof examples/chacha20_neon/*.goal.thy $O/
PEL_SEP_SECS=900 PEL_OLD=0 PEL_LEAF=drive PEL_ISEL=1 PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
cc -O2 -o $O/chacha_ref examples/chacha20_neon/chacha_ref.c
python3 -I examples/chacha20_neon/vectors.py $O/build/chacha20_neon
python3 -I examples/chacha20_neon/bench.py $O/build/chacha20_neon $O/chacha_ref
