#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/hilbert
python3 -I -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/hilbert/*.pel examples/hilbert/*.peli examples/hilbert/pel.toml $O/
PEL_OLD=0 PEL_LEAF=drive PEL_ISEL=1 PEL_SEP_SECS=${PEL_SEP_SECS:-600} python3 -I hol/guard.py ${PEL:-./target/release/pel} build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
if grep -q "old script" $O.out; then echo "hilbert: a function fell back to the old script"; cat $O.out; exit 1; fi
python3 -I examples/hilbert/hilbert.py $O/build/hilbert
grep -E "proved and linked|guard:" $O.out
echo "hilbert: an answer of 1 means the formula in the input has a derivation, proved on the new path"
