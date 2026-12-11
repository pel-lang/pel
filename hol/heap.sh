#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
O=build/projects/heap_list
rm -rf $O
mkdir -p $O
cp examples/heap_list/*.* $O/
python3 -I hol/guard.py ./target/release/pel build $O > $O.out 2>&1 || { cat $O.out; exit 1; }
python3 -I hol/roundtrip.py --quiet examples/heap_list $O/build
for f in alloc free push_front length length_rec count reverse free_all build finish drive main; do
  grep -q "  $f: separation logic" $O.out || { echo "heap_list: $f is not proved on the new path"; cat $O.out; exit 1; }
done
[ "$(printf 'hello' | $O/build/heap_list | od -An -tx1 | tr -d ' \n')" = "686f05" ] || { echo "heap_list: wrong output for hello"; exit 1; }
[ "$(printf 'helloworld' | $O/build/heap_list | od -An -tx1 | tr -d ' \n')" = "68640a" ] || { echo "heap_list: wrong output for helloworld"; exit 1; }
[ -z "$(printf '' | $O/build/heap_list | od -An -tx1 | tr -d ' \n')" ] || { echo "heap_list: output for the empty input"; exit 1; }
[ "$(head -c 200000 /dev/zero | tr '\0' 'a' | $O/build/heap_list | od -An -tx1 | tr -d ' \n')" = "6161ff" ] || { echo "heap_list: wrong output when the heap is full"; exit 1; }
echo "heap: heap_list proved on the new path, runs with the expected output"
