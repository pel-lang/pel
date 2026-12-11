#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
O=build/chacha20_neon
mkdir -p $O
cp examples/chacha20_neon/*.pel examples/chacha20_neon/*.peli examples/chacha20_neon/pel.toml examples/chacha20_neon/core.code examples/chacha20_neon/core.proof examples/chacha20_neon/core.lemmas examples/chacha20_neon/*.labels examples/chacha20_neon/main.*.proof examples/chacha20_neon/xorblk.*.proof examples/chacha20_neon/*.goal.thy $O/
here=$(pwd)
rm -rf $O/gen
mkdir -p $O/gen
(cd $O/gen && python3 -I $here/examples/chacha20_neon/core.py > /dev/null && python3 -I $here/examples/chacha20_neon/labels.py)
for f in core.code core.proof core.lemmas main.30.assert.proof main.32.assert.proof xorblk.19.assert.proof xorblk.23.assert.proof xorblk.27.assert.proof xorblk.31.assert.proof; do
  cmp $O/gen/$f examples/chacha20_neon/$f
done
PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I hol/roundtrip.py --quiet examples/chacha20_neon $O/build
cc -O2 -o $O/chacha_ref examples/chacha20_neon/chacha_ref.c
python3 -I examples/chacha20_neon/vectors.py $O/build/chacha20_neon
python3 -I examples/chacha20_neon/bench.py $O/build/chacha20_neon $O/chacha_ref
python3 -I hol/ct.py --without=main $O/build
python3 -I hol/checkall.py --go ./target/release/pel-check --py none --jobs 1 --log build/checkall/chacha20_neon $O/build/ct
