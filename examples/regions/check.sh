#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/regions
python3 -I -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/regions/*.pel examples/regions/*.peli examples/regions/pel.toml $O/
python3 -I hol/guard.py ${PEL:-./target/release/pel} build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
python3 -I hol/roundtrip.py --quiet examples/regions $O/build
if grep -q "old script" $O.out; then echo "regions: a function fell back to the old script"; cat $O.out; exit 1; fi
if grep -l -E "frame_out|clear|vl_frame|same_out" examples/regions/*.pel examples/regions/*.peli; then echo "regions: a cross-structure fact is back"; exit 1; fi
[ "$(printf 'hello' | $O/build/regions | od -An -tx1 | tr -d ' \n')" = "686f0501" ] || { echo "regions: wrong output for hello"; exit 1; }
[ "$(printf 'abcabca' | $O/build/regions | od -An -tx1 | tr -d ' \n')" = "61610703" ] || { echo "regions: wrong output for abcabca"; exit 1; }
[ -z "$(printf '' | $O/build/regions | od -An -tx1 | tr -d ' \n')" ] || { echo "regions: output for the empty input"; exit 1; }
python3 -I examples/regions/regions.py $O/build/regions
grep -E "proved and linked|guard:" $O.out
echo "regions: proved on the new path with no cross-structure fact, runs with the expected output"
