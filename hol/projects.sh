#!/bin/sh
set -e
cd "$(dirname "$0")/.."
cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
mkdir -p build/projects
build() {
  mkdir -p build/projects/$1
  rm -f build/projects/$1/*.pel build/projects/$1/*.peli build/projects/$1/*.hints build/projects/$1/*.tests
  cp examples/$1/*.* build/projects/$1/
  python3 -I hol/guard.py ./target/release/pel build build/projects/$1 > build/projects/$1.out 2>&1
}
build upcase || { cat build/projects/upcase.out; exit 1; }
cat build/projects/upcase.out
pids=""
for name in add reverse copy sum; do
  build $name &
  pids="$pids $!:$name"
done
failed=0
for pn in $pids; do
  wait ${pn%%:*} || failed=1
  cat build/projects/${pn##*:}.out
done
[ $failed = 0 ] || exit 1
got=$(printf 'Hello, World 123' | build/projects/upcase/build/upcase)
test "$got" = "HELLO, WORLD 123"
got=$(printf '20 22\n' | build/projects/add/build/add)
test "$got" = "42"
got=$(printf '4294967295 1' | build/projects/add/build/add)
test "$got" = ""
got=$(printf 'abc123' | build/projects/reverse/build/reverse)
test "$got" = "321cba"
got=$(printf '20 22\n' | build/projects/sum/build/sum)
test "$got" = "42"
got=$(printf '4294967295 1' | build/projects/sum/build/sum)
test "$got" = ""
got=$(printf 'hello' | build/projects/copy/build/copy)
test "$got" = "hello"
rm -rf build/projects/alias
mkdir -p build/projects/alias
cp examples/copy/copy.pel build/projects/alias/
sed 's/copy(input, out)/copy(out, out)/' examples/copy/main.pel > build/projects/alias/main.pel
grep -q "copy(out, out)" build/projects/alias/main.pel
if ./target/release/pel build build/projects/alias > build/projects/alias.log 2>&1; then
  echo "an aliased call was accepted"
  exit 1
fi
grep -q "both & and &mut" build/projects/alias.log
mkdir -p build/projects/badhint
cp examples/reverse/main.pel build/projects/badhint/
sed 's/out\[j\] == input\[n - 1 - j\]/out[j] == input[j]/' examples/reverse/main.hints > build/projects/badhint/main.hints
grep -q "out\[j\] == input\[j\]" build/projects/badhint/main.hints
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/badhint > build/projects/badhint.log 2>&1; then
  echo "a false hint was accepted"
  exit 1
fi
grep -q "could not prove" build/projects/badhint.log
mkdir -p build/projects/bad
sed 's/c <= 122 {/c <= 123 {/' examples/upcase/main.pel > build/projects/bad/main.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/bad > build/projects/bad.log 2>&1; then
  echo "a wrong program was accepted"
  exit 1
fi
grep -q "could not prove that main meets its contract" build/projects/bad.log
mkdir -p build/projects/badassert
sed 's/i = i + 1;/assert out[i] == input[i];\
        i = i + 1;/' examples/upcase/main.pel > build/projects/badassert/main.pel
grep -q "assert out" build/projects/badassert/main.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/badassert > build/projects/badassert.log 2>&1; then
  echo "a false assert was accepted"
  exit 1
fi
grep -q "could not prove" build/projects/badassert.log
echo "projects: ok"
