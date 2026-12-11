#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/derive
python3 -I -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/derive/*.pel examples/derive/*.peli examples/derive/pel.toml $O/
python3 -I hol/guard.py ${PEL:-./target/release/pel} build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
python3 -I hol/roundtrip.py --quiet examples/derive $O/build
if grep -q "old script" $O.out; then echo "derive: a function fell back to the old script"; cat $O.out; exit 1; fi
[ "$(printf '\001\000\000\002\001\000\000\001\002' | $O/build/derive | od -An -tu1 | tr -d ' \n')" = "7" ] || { echo "derive: wrong output"; exit 1; }
python3 -I examples/derive/derive.py $O/build/derive
grep -E "proved and linked|guard:" $O.out
echo "derive: every number in the table has a derivation, proved on the new path"
