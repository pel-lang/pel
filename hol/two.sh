#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/heap_two
rm -rf $O
mkdir -p $O
cp examples/heap_two/*.* $O/
python3 -I hol/guard.py ${PEL:-./target/release/pel} build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
python3 -I hol/roundtrip.py --quiet examples/heap_two $O/build
for f in alloc push_front vec_new vec_push vec_get vec_grow ladd vadd vgrow drive main; do
  grep -q "  $f: separation logic" $O.out || { echo "heap_two: $f is not proved on the new path"; cat $O.out; exit 1; }
done
[ "$(printf 'hello' | $O/build/heap_two | od -An -tx1 | tr -d ' \n')" = "686f05" ] || { echo "heap_two: wrong output for hello"; exit 1; }
[ "$(printf 'helloworld' | $O/build/heap_two | od -An -tx1 | tr -d ' \n')" = "68640a" ] || { echo "heap_two: wrong output for helloworld"; exit 1; }
[ -z "$(printf '' | $O/build/heap_two | od -An -tx1 | tr -d ' \n')" ] || { echo "heap_two: output for the empty input"; exit 1; }
[ "$(head -c 1000 /dev/zero | tr '\0' 'a' | $O/build/heap_two | od -An -tx1 | tr -d ' \n')" = "6161c8" ] || { echo "heap_two: wrong output for 1000 bytes"; exit 1; }
echo "two: heap_two proved on the new path, runs with the expected output"
