#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/regs
rm -rf $O
mkdir -p $O
cp examples/regs/*.* $O/
python3 -I hol/guard.py ${PEL:-./target/release/pel} build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
python3 -I hol/roundtrip.py --quiet examples/regs $O/build
for f in get six scan main; do
  grep -q "  $f: separation logic" $O.out || { echo "regs: $f is not proved on the new path"; cat $O.out; exit 1; }
done
[ "$($O/build/regs < /dev/null)" = "3008" ] || { echo "regs: wrong output"; exit 1; }
echo "regs: proved on the new path, runs with the expected output"
