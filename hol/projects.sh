#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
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
for name in add reverse copy sum relay job task marks tally frames depth walk twobuf pingpong threebuf round part split marks2 window pair twice stash both fan mix arena pieces named trusted given given_whole given_calls three threeparts bare plain last count utf8 lemma unequal base64 bsearch flip peak private fill reads ifread evmix; do
  build $name &
  pids="$pids $!:$name"
done
failed=0
for pn in $pids; do
  wait ${pn%%:*} || failed=1
  cat build/projects/${pn##*:}.out
done
[ $failed = 0 ] || exit 1
for pn in $pids; do
  PEL_FRESH=0 ./target/release/pel door build/projects/${pn##*:} --all > build/projects/${pn##*:}.door.log 2>&1 || { cat build/projects/${pn##*:}.door.log; exit 1; }
done
python3 -I hol/doors.py $(for pn in $pids; do echo build/projects/${pn##*:}; done)
echo "doors: ok"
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
got=$(printf 'hello' | build/projects/relay/build/relay)
test "$got" = "hello"
got=$(printf '123456789012345678901234567890123' | build/projects/relay/build/relay)
test "$got" = "123456789012345678901234567890123"
got=$(printf 'hello' | build/projects/job/build/job)
test "$got" = "hello"
got=$(printf 'hello' | build/projects/task/build/task)
test "$got" = "hello"
got=$(printf 'x' | build/projects/marks/build/marks)
test "$got" = "A"
got=$(printf 'x' | build/projects/tally/build/tally)
test "$got" = "B"
got=$(printf 'z' | build/projects/frames/build/frames)
test "$got" = "T"
got=$(printf '\002ab' | build/projects/frames/build/frames)
test "$got" = "C"
got=$(printf 'abc' | build/projects/depth/build/depth)
test "$got" = "D"
got=$(printf '0a00b0' | build/projects/walk/build/walk)
test "$got" = "4"
got=$(printf 'hello' | build/projects/twobuf/build/twobuf)
test "$got" = "hello"
got=$(printf 'abc' | build/projects/pingpong/build/pingpong)
test "$got" = "D"
got=$(printf 'hello' | build/projects/threebuf/build/threebuf)
test "$got" = "hello"
got=$(printf 'abcdefghijk' | build/projects/round/build/round)
test "$got" = "L"
got=$(printf 'abcdef' | build/projects/part/build/part)
test "$got" = "f"
got=$(printf 'hello' | build/projects/split/build/split)
test "$got" = "ABAB"
got=$(printf 'hello' | build/projects/marks2/build/marks2)
test "$got" = "XXXXX"
got=$(printf 'abcdef' | build/projects/window/build/window)
test "$got" = "cd"
got=$(printf '' | build/projects/pair/build/pair | od -An -c | tr -d ' ')
test "$got" = 'A\0B\0'
got=$(printf 'abc' | build/projects/twice/build/twice)
test "$got" = "abcabc"
grep -q "theorem: program_traces" build/projects/twice.out
dd if=build/projects/twice/build/twice.linux bs=256 skip=1 2>/dev/null | cmp - build/projects/twice/build/linux.bin
grep -q "theorem: program_serves" build/projects/twice.out
dd if=build/projects/twice/build/twice.serve bs=256 skip=1 2>/dev/null | cmp - build/projects/twice/build/serve.bin
grep -q "theorem: program_serves" build/projects/last.out
dd if=build/projects/last/build/last.serve bs=256 skip=1 2>/dev/null | cmp - build/projects/last/build/serve.bin
grep -q "theorem: program_serves" build/projects/count.out
dd if=build/projects/count/build/count.serve bs=256 skip=1 2>/dev/null | cmp - build/projects/count/build/serve.bin
if grep -q "theorem: program_traces" build/projects/trusted.out; then
  echo "a program with a trusted function got a whole-program theorem"
  exit 1
fi
got=$(printf 'ab' | build/projects/stash/build/stash)
test "$got" = "abab"
got=$(printf 'ab' | build/projects/both/build/both)
test "$got" = "ab"
got=$(printf 'abc' | build/projects/fan/build/fan)
test "$got" = "abcabc"
got=$(printf 'abc' | build/projects/mix/build/mix)
test "$got" = "7bc9bc"
got=$(printf 'two pieces' | build/projects/arena/build/arena)
test "$got" = "two pieces"
got=$(printf 'two pieces' | build/projects/pieces/build/pieces)
test "$got" = "two pieces"
got=$(printf 'abcd' | build/projects/named/build/named)
test "$got" = "cbad"
got=$(printf 'heya' | build/projects/bare/build/bare)
test "$got" = "Aeya"
got=$(printf 'abc' | build/projects/plain/build/plain)
test "$got" = "aBc"
got=$(printf 'hello' | build/projects/trusted/build/trusted)
test "$got" = "hello"
grep -q "trusted, not proved: copy" build/projects/trusted.out
grep -q "(!f q n. installed pel_copy_code f q" build/projects/trusted/build/program.thy
if grep -q "installed pel_copy_code f q /" build/projects/copy/build/program.thy; then
  echo "a proved function left an assumption in the final theorem"
  exit 1
fi
rm -rf build/projects/wrong
mkdir -p build/projects/wrong
cp examples/trusted/main.pel build/projects/wrong/
sed 's/return src.len();/return 0;/' examples/trusted/copy.pel > build/projects/wrong/copy.pel
grep -q "return 0;" build/projects/wrong/copy.pel
./target/release/pel build build/projects/wrong > build/projects/wrong.log 2>&1
grep -q "trusted, not proved: copy" build/projects/wrong.log
sed 's/pub trust fn/pub fn/' build/projects/wrong/copy.pel > build/projects/wrong/copy.tmp
mv build/projects/wrong/copy.tmp build/projects/wrong/copy.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/wrong > build/projects/wrong.log 2>&1; then
  echo "a wrong function was accepted without trust"
  exit 1
fi
got=$(printf 'hello' | build/projects/three/build/three)
test "$got" = "hello"
got=$(printf 'x' | build/projects/threeparts/build/threeparts | od -An -tu1 | tr -d ' \n')
test "$got" = "3"
got=$(printf 'word at a time, 21b' | build/projects/given/build/given)
test "$got" = "word at a time, 21b"
grep -q "given, not compiled: copy" build/projects/given.out
if grep -q "installed pel_copy_code f q /" build/projects/given/build/program.thy; then
  echo "a given function left an assumption in the final theorem"
  exit 1
fi
got=$(printf 'abc' | build/projects/private/build/private)
test "$got" = "E"
grep -qF "arm_conv (\\i. i + 10) 9" build/projects/private/build/program.thy
rm -rf build/projects/private_bad
mkdir -p build/projects/private_bad
cp examples/private/*.* build/projects/private_bad/
sed 's/let s = f(n);/let s = g(n);/' examples/private/main.pel > build/projects/private_bad/main.pel
grep -q "g(n)" build/projects/private_bad/main.pel
if ./target/release/pel build build/projects/private_bad > build/projects/private_bad.log 2>&1; then
  echo "a compiled caller of a private convention was accepted"
  exit 1
fi
grep -q "only a function given with its proof may call g" build/projects/private_bad.log
cp examples/private/main.pel build/projects/private_bad/
sed 's/i + 10/i + 11/' examples/private/g.pel > build/projects/private_bad/g.pel
grep -q "i + 11" build/projects/private_bad/g.pel
if ./target/release/pel build build/projects/private_bad > build/projects/private_bad.log 2>&1; then
  echo "a given proof was accepted for another convention than the source states"
  exit 1
fi
grep -q "contracts: match build/projects/count/approved.lock" build/projects/count.out
grep -q "contracts: not under approval" build/projects/upcase.out
rm -rf build/projects/unapproved
mkdir -p build/projects/unapproved
cp examples/count/*.* build/projects/unapproved/
sed 's/out\[0\] == old(state)\[0\] + 48/out[0] == old(state)[0] + 49/' examples/count/main.pel > build/projects/unapproved/main.pel
grep -q "old(state)\[0\] + 49" build/projects/unapproved/main.pel
if ./target/release/pel build build/projects/unapproved > build/projects/unapproved.log 2>&1; then
  echo "a changed contract was built without approval"
  exit 1
fi
grep -q "main: ensures (pel_main_ensures) changed" build/projects/unapproved.log
grep -q "run .pel approve" build/projects/unapproved.log
if grep -q "proving" build/projects/unapproved.log; then
  echo "a changed contract was refused only after proving"
  exit 1
fi
rm -rf build/projects/forged
mkdir -p build/projects/forged
cp examples/given_whole/main.pel examples/given_whole/copy.pel build/projects/forged/
sed '1s/Addi 5 5 1/Addi 5 5 2/' examples/given_whole/copy.thy > build/projects/forged/copy.thy
grep -q "Addi 5 5 2" build/projects/forged/copy.thy
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/forged > build/projects/forged.log 2>&1; then
  echo "given code that its proof does not cover was accepted"
  exit 1
fi
grep -q "could not prove that copy meets its contract" build/projects/forged.log
rm -rf build/projects/forged2
mkdir -p build/projects/forged2
cp examples/given/main.pel examples/given/copy.pel examples/given/copy.proof examples/given/copy.lemmas build/projects/forged2/
sed 's/Addi 5 5 1/Addi 5 5 2/' examples/given/copy.code > build/projects/forged2/copy.code
grep -q "Addi 5 5 2" build/projects/forged2/copy.code
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/forged2 > build/projects/forged2.log 2>&1; then
  echo "given code that its proof does not cover was accepted through the second door"
  exit 1
fi
grep -q "copy.proof line" build/projects/forged2.log
got=$(printf 'two callees' | build/projects/given_calls/build/given_calls)
test "$got" = "two callees"
grep -q "given, not compiled: mid" build/projects/given_calls.out
grep -q "meets f q (n + 96 + 16) pel_mid_writes pel_mid_spec" build/projects/given_calls/build/mid_body.thy
rm -rf build/projects/forged3
mkdir -p build/projects/forged3
cp examples/given_calls/*.pel build/projects/forged3/
sed -e '1s/(Movz 4 1)/(Movz 4 0)/' -e '/^define pel_mid_inner/s/(Movz 4 1)/(Movz 4 0)/' examples/given_calls/mid.thy > build/projects/forged3/mid.thy
grep -q "^define pel_mid_inner = .*Movz 4 0" build/projects/forged3/mid.thy
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/forged3 > build/projects/forged3.log 2>&1; then
  echo "given code that calls the wrong function was accepted"
  exit 1
fi
grep -q "could not prove that mid meets its contract" build/projects/forged3.log
rm -rf build/projects/forged4
mkdir -p build/projects/forged4
cp examples/given_calls/*.* build/projects/forged4/
sed 's/ stack 112;/;/' examples/given_calls/mid.pel > build/projects/forged4/mid.pel
if grep -q "stack" build/projects/forged4/mid.pel || ! grep -q "calls copy, mark;" build/projects/forged4/mid.pel; then
  echo "the stack test did not change mid.pel"
  exit 1
fi
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/forged4 > build/projects/forged4.log 2>&1; then
  echo "a given function was accepted with less stack than its proof needs"
  exit 1
fi
grep -q "could not prove that mid meets its contract" build/projects/forged4.log
grep -q "given, not compiled: fill" build/projects/fill.out
grep -q "theorem: program_traces" build/projects/fill.out
grep -q "contracts: match build/projects/fill/approved.lock" build/projects/fill.out
grep -q "meets2 tlog (sys_conv lo hi m0) (n + 96) pel_main_writes pel_main_allowed pel_main_spec q" build/projects/fill/build/main_body.thy
rm -rf build/projects/reg31
mkdir -p build/projects/reg31
cp examples/given/main.pel examples/given/copy.pel examples/given/copy.proof examples/given/copy.lemmas build/projects/reg31/
sed 's/^Cons (Movz 10 8)/Cons (Mov 12 31) (Cons (Movz 10 8)/; s/Nil)*$/&)/' examples/given/copy.code > build/projects/reg31/copy.code
grep -q "^Cons (Mov 12 31)" build/projects/reg31/copy.code
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/reg31 > build/projects/reg31.log 2>&1; then
  echo "given code that names register 31 was accepted"
  exit 1
fi
grep -q "pel_copy_installed" build/projects/reg31.log
rm -rf build/projects/tworeads
mkdir -p build/projects/tworeads
cp examples/fill/*.pel examples/fill/main.thy build/projects/tworeads/
sed '1s/(Cons Undefined (Cons (Cmp 2 0)/(Cons Undefined (Cons Undefined (Cons (Cmp 2 0)/; 1s/);$/));/' examples/fill/fill.thy > build/projects/tworeads/fill.thy
grep -q "Cons Undefined (Cons Undefined" build/projects/tworeads/fill.thy
if ./target/release/pel build build/projects/tworeads > build/projects/tworeads.log 2>&1; then
  echo "code that reads twice was accepted against a contract that allows one read"
  exit 1
fi
grep -q "fill_body.thy" build/projects/tworeads.log
rm -rf build/projects/weakread
mkdir -p build/projects/weakread
cp examples/fill/*.pel examples/fill/main.thy build/projects/weakread/
sed 's/^theorem pel_fill_contract:/theorem fill_strong:/' examples/fill/fill.thy > build/projects/weakread/fill.thy
cat >> build/projects/weakread/fill.thy <<'EOF'

theorem allow_more: !N C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) A1 Z q.
  meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M A Z q ==>
  (!a h t t1. A a h t t1 ==> A1 a h t t1) ==> meets2_any N C n M A1 Z q
proof
  intro; have m "meets2_any (N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q" { assumption }
  unfold_at m [meets2_any_def]; unfold [meets2_any_def]; intro
  obtain "?k. ends ((N:(num -> bool) -> (num -> bool) -> 's -> 't -> 's -> 't -> bool) R W) ((A:(num -> num) -> (num -> num) -> 't -> 't -> bool) (c_args C s) (c_mem C s) t) k (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) s t"
    { apply h3 >> assumption }
  exists "k"
  apply ends_weak "N R W" "A (c_args C s) (c_mem C s) t" "A1 (c_args C s) (c_mem C s) t" "\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)"
    >> { assumption | { intro; apply h2; assumption } | { intro; conjs >> assumption } }
qed

theorem pel_fill_contract: !m0 lo hi q n. placed pel_fill_code m0 q /\ lo <= q /\ q + pel_fill_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_fill_writes (\a h t t1. T) pel_fill_spec q
proof
  intro; apply allow_more "tlog" "sys_conv lo hi m0" "n" "pel_fill_writes" "pel_fill_allowed" >> { { apply fill_strong >> assumption } | { intro; simp } }
qed
EOF
if ./target/release/pel build build/projects/weakread > build/projects/weakread.log 2>&1; then
  echo "a proof for a weaker allowed was accepted"
  exit 1
fi
grep -q "pel_fill_accepted: line [0-9]*: apply: the fact does not match the goal" build/projects/weakread.log
rm -rf build/projects/evcaller
mkdir -p build/projects/evcaller
cp examples/fill/fill.pel examples/fill/fill.thy build/projects/evcaller/
printf 'pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)\n    requires out.len() <= 1048576\n    ensures r <= out.len()\n{\n    let r = fill(out);\n    return r;\n}\n' > build/projects/evcaller/main.pel
if ./target/release/pel build build/projects/evcaller > build/projects/evcaller.log 2>&1; then
  echo "a compiled caller of a function with events was accepted"
  exit 1
fi
grep -q "main calls fill, which reads, so the contract of main must say what it reads too" build/projects/evcaller.log
if grep -q "proving" build/projects/evcaller.log; then
  echo "a compiled caller without a reads clause was refused only after proving"
  exit 1
fi
grep -q "compiled, with events: twice, main" build/projects/reads.out
grep -q "theorem: program_traces" build/projects/reads.out
grep -q "contracts: match build/projects/reads/approved.lock" build/projects/reads.out
grep -q "meets2 tlog (sys_conv lo hi m0) (n + 96) pel_twice_writes anyl pel_twice_spec q" build/projects/reads/build/twice_body.thy
grep -q "meets2 tlog (sys_conv lo hi m0) n (pickm pel_fill_writes (pickm pel_half_writes pel_twice_writes)) anyl (pick2 pel_fill_spec (pick2 (liftq pel_half_spec) pel_twice_spec))" build/projects/reads/build/main_body.thy
rm -rf build/projects/onetwice
mkdir -p build/projects/onetwice
cp examples/reads/*.* build/projects/onetwice/
sed 's/reads at most 2 times, at most a.len() + b.len() bytes/reads at most 1 time, at most a.len() + b.len() bytes/' examples/reads/twice.pel > build/projects/onetwice/twice.pel
grep -q "at most 1 time" build/projects/onetwice/twice.pel
if ./target/release/pel build build/projects/onetwice > build/projects/onetwice.log 2>&1; then
  echo "twice, which reads twice, was accepted with a clause that allows one read"
  exit 1
fi
grep -q "could not prove that twice meets its contract" build/projects/onetwice.log
rm -rf build/projects/noclause
mkdir -p build/projects/noclause
cp examples/reads/*.* build/projects/noclause/
grep -v "reads at most 2 times" examples/reads/twice.pel | sed 's/        r == read.len(),//' > build/projects/noclause/twice.pel
if grep -q "reads at most" build/projects/noclause/twice.pel; then
  echo "the reads clause of twice was not removed"
  exit 1
fi
if ./target/release/pel build build/projects/noclause > build/projects/noclause.log 2>&1; then
  echo "a compiled caller of a reader without a reads clause was accepted"
  exit 1
fi
grep -q "twice calls fill, which reads, so the contract of twice must say what it reads too" build/projects/noclause.log
if grep -q "proving" build/projects/noclause.log; then
  echo "a compiled caller without a reads clause was refused only after proving"
  exit 1
fi
rm -rf build/projects/loopread
mkdir -p build/projects/loopread
cp examples/reads/*.* build/projects/loopread/
printf 'pub fn twice(a: &mut [u8], b: &mut [u8]) -> (r: usize)\n    requires a.len() <= 1048576, b.len() <= 1048576\n    ensures r <= a.len() + b.len()\n    reads at most a.len() + 1 times, at most a.len() + b.len() bytes\n{\n    let x = fill(b);\n    let mut i: usize = 0;\n    while i < a.len()\n        invariant i <= a.len()\n        decreases a.len() - i\n    {\n        let y = fill(&mut a[i..i + 1]);\n        i = i + 1;\n    }\n    return x;\n}\n' > build/projects/loopread/twice.pel
grep -q "while i < a.len()" build/projects/loopread/twice.pel
if ./target/release/pel build build/projects/loopread > build/projects/loopread.log 2>&1; then
  echo "a call that reads inside a loop was accepted"
  exit 1
fi
grep -q "twice calls fill, which reads, inside a loop or a match; calls that read stand in straight-line code or in an if" build/projects/loopread.log
if grep -q "proving" build/projects/loopread.log; then
  echo "a call that reads inside a loop was refused only after proving"
  exit 1
fi
grep -q "compiled, with events: main" build/projects/ifread.out
grep -q "theorem: program_traces" build/projects/ifread.out
grep -q "given, not compiled: rd" build/projects/evmix.out
grep -q "compiled, with events: main" build/projects/evmix.out
grep -q "theorem: program_traces" build/projects/evmix.out
grep -q "meets2 tlog (sys_conv lo hi m0) (n + 96 + 16) pel_rd_writes pel_rd_allowed pel_rd_spec q" build/projects/evmix/build/rd_body.thy
rm -rf build/projects/evconv
mkdir -p build/projects/evconv
cp examples/reads/fill.pel examples/reads/fill.thy examples/private/g.pel examples/private/g.thy build/projects/evconv/
printf 'pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)\n    requires out.len() == 1048576\n    ensures r <= 4\n    reads at most 1 time, at most 4 bytes\n{\n    let k = fill(&mut out[0..4]);\n    let n: u64 = 3;\n    let s = g(n);\n    return k;\n}\n' > build/projects/evconv/main.pel
if ./target/release/pel build build/projects/evconv > build/projects/evconv.log 2>&1; then
  echo "a compiled caller of a private convention was accepted in a program with events"
  exit 1
fi
grep -q "only a function given with its proof may call g" build/projects/evconv.log
rm -rf build/projects/evrec
mkdir -p build/projects/evrec
cp examples/depth/sumto.pel examples/reads/fill.pel examples/reads/fill.thy build/projects/evrec/
printf 'pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)\n    requires out.len() == 1048576\n    ensures r <= 4\n    reads at most 1 time, at most 4 bytes\n{\n    let k = fill(&mut out[0..4]);\n    let n: u64 = 3;\n    let s = sumto(n);\n    return k;\n}\n' > build/projects/evrec/main.pel
./target/release/pel build build/projects/evrec > build/projects/evrec.log 2>&1 || { cat build/projects/evrec.log; exit 1; }
grep -q "theorem: program_traces" build/projects/evrec.log
rm -rf build/projects/mainreads
mkdir -p build/projects/mainreads
cp examples/reads/*.* build/projects/mainreads/
sed 's/reads at most 3 times/reads at most 4 times/' examples/reads/main.pel > build/projects/mainreads/main.pel
grep -q "4 times" build/projects/mainreads/main.pel
if ./target/release/pel build build/projects/mainreads > build/projects/mainreads.log 2>&1; then
  echo "a changed reads clause of a compiled main was built without approval"
  exit 1
fi
grep -q "main: reads (pel_main_may) changed" build/projects/mainreads.log
if grep -q "proving" build/projects/mainreads.log; then
  echo "a changed reads clause of a compiled main was refused only after proving"
  exit 1
fi
rm -rf build/projects/allreads
mkdir -p build/projects/allreads
cp examples/reads/*.pel examples/reads/fill.thy build/projects/allreads/
./target/release/pel approve build/projects/allreads --all > build/projects/allreads.log 2>&1
sed 's/reads at most 2 times/reads at most 3 times/' examples/reads/twice.pel > build/projects/allreads/twice.pel
grep -q "3 times" build/projects/allreads/twice.pel
if ./target/release/pel build build/projects/allreads >> build/projects/allreads.log 2>&1; then
  echo "a changed reads clause of twice was built without approval under --all"
  exit 1
fi
grep -q "twice: reads (pel_twice_may) changed" build/projects/allreads.log
if grep -q "proving" build/projects/allreads.log; then
  echo "a changed reads clause of twice was refused only after proving"
  exit 1
fi
rm -rf build/projects/morereads
mkdir -p build/projects/morereads
cp examples/fill/*.* build/projects/morereads/
sed 's/reads at most 1 time, at most out.len() bytes/reads at most 2 times, at most out.len() bytes/' examples/fill/main.pel > build/projects/morereads/main.pel
grep -q "2 times" build/projects/morereads/main.pel
if ./target/release/pel build build/projects/morereads > build/projects/morereads.log 2>&1; then
  echo "a changed reads clause was built without approval"
  exit 1
fi
grep -q "main: reads (pel_main_may) changed" build/projects/morereads.log
if grep -q "proving" build/projects/morereads.log; then
  echo "a changed reads clause was refused only after proving"
  exit 1
fi
image=${PEL_LINUX_IMAGE:-ubuntu:24.04}
if command -v docker > /dev/null 2>&1 && docker image inspect "$image" > /dev/null 2>&1; then
  linux() {
    docker run --rm -i --network none -v "$(pwd)/build/projects/$1/build:/w:ro" "$image" /w/$1.linux
  }
  got=$(printf 'heya' | linux bare)
  test "$got" = "Aeya"
  got=$(printf 'two pieces' | linux pieces)
  test "$got" = "two pieces"
  got=$(printf 'hello' | linux upcase)
  test "$got" = "HELLO"
  got=$(head -c 300000 /dev/zero | tr '\0' 'b' | linux bare | wc -c)
  test "$got" -eq 300000
  if head -c 1048577 /dev/zero | linux bare > /dev/null; then
    echo "an input that is too large was accepted on linux"
    exit 1
  fi
  got=$(printf 'one' | linux fill)
  test "$got" = ""
  got=$( (sleep 2; printf 'one\n'; sleep 1; printf '\004'; sleep 1; printf 'two\n'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/fill/build:/w:ro" "$image" script -qec "stty -echo; /w/fill.linux" /dev/null | tr -d '\r')
  test "$got" = "two"
  got=$( (sleep 2; printf 'one\n'; sleep 1; printf '\004'; sleep 1; printf 'two\n'; sleep 1; printf 'six\n'; sleep 1; printf 'ten\n'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/reads/build:/w:ro" "$image" script -qec "stty -echo; /w/reads.linux" /dev/null | tr -d '\r')
  test "$got" = "$(printf 'two\nsix\nten')"
  got=$( (sleep 2; printf 'q\n'; sleep 1; printf '\004'; sleep 1; printf 'ab\n'; sleep 1; printf 'cd\n'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/ifread/build:/w:ro" "$image" script -qec "stty -echo; /w/ifread.linux" /dev/null | tr -d '\r\000')
  test "$got" = "$(printf 'ab\ncd')"
  got=$( (sleep 2; printf 'q\n'; sleep 1; printf '\004'; sleep 1; printf 'xy\n'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/evmix/build:/w:ro" "$image" script -qec "stty -echo; /w/evmix.linux" /dev/null | tr -d '\r\000')
  test "$got" = "xy"
  echo "linux: ok"
else
  echo "linux: skipped (no docker image $image)"
fi
rm -rf build/projects/longpart
mkdir -p build/projects/longpart
cp examples/named/copy.pel examples/named/main.pel build/projects/longpart/
sed 's/s\[2\.\.4\]/s[2..9]/' examples/named/swap2.pel > build/projects/longpart/swap2.pel
grep -q "s\[2..9\]" build/projects/longpart/swap2.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/longpart > build/projects/longpart.log 2>&1; then
  echo "a named part past the end of its slice was accepted"
  exit 1
fi
grep -q "line 11: this assert" build/projects/longpart.log
rm -rf build/projects/clash
mkdir -p build/projects/clash
cp examples/pair/fill2.pel build/projects/clash/
sed 's/out\[0..2\]/out[0..3]/' examples/pair/main.pel > build/projects/clash/main.pel
grep -q "out\[0..3\]" build/projects/clash/main.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/clash > build/projects/clash.log 2>&1; then
  echo "two written parts that overlap were accepted"
  exit 1
fi
grep -q "the requires of fill2 at this call" build/projects/clash.log
rm -rf build/projects/overlap
mkdir -p build/projects/overlap
cp examples/split/copy.pel build/projects/overlap/
sed 's/out\[2..4\]/out[1..3]/' examples/split/main.pel > build/projects/overlap/main.pel
grep -q "out\[1..3\]" build/projects/overlap/main.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/overlap > build/projects/overlap.log 2>&1; then
  echo "two parts that overlap were accepted"
  exit 1
fi
grep -q "the requires of copy at this call" build/projects/overlap.log
rm -rf build/projects/smallarray
mkdir -p build/projects/smallarray
cp examples/relay/copy_n.pel build/projects/smallarray/
sed 's/let mut tmp: \[u8; 32\];/let mut tmp: [u8; 16];/' examples/relay/main.pel > build/projects/smallarray/main.pel
grep -q "u8; 16" build/projects/smallarray/main.pel
if PEL_LABEL_SECS=15 ./target/release/pel build build/projects/smallarray > build/projects/smallarray.log 2>&1; then
  echo "a write past a stack array was accepted"
  exit 1
fi
grep -q "the requires of copy_n at this call" build/projects/smallarray.log
rm -rf build/projects/badmain
mkdir -p build/projects/badmain
cp examples/relay/copy_n.pel build/projects/badmain/
sed 's/    requires input.len() <= out.len()/    requires input.len() <= out.len(), input.len() <= 32/' examples/relay/main.pel > build/projects/badmain/main.pel
grep -q "input.len() <= 32" build/projects/badmain/main.pel
if ./target/release/pel build build/projects/badmain > build/projects/badmain.log 2>&1; then
  echo "a main that requires more than the start code gives was accepted"
  exit 1
fi
grep -q "main requires more than the start code gives" build/projects/badmain.log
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
got=$(printf 'hello' | build/projects/base64/build/base64)
test "$got" = "aGVsbG8="
got=$(printf 'cabcd' | build/projects/bsearch/build/bsearch | od -An -tu1 | tr -d ' ')
test "$got" = "3"
got=$(printf 'zabcd' | build/projects/bsearch/build/bsearch | od -An -tu1 | tr -d ' ')
test "$got" = "0"
got=$(printf 'abzcd' | build/projects/peak/build/peak)
test "$got" = "z"
got=$(printf 'hello!' | build/projects/flip/build/flip)
test "$got" = "!olleh"
got=$(printf 'ab' | build/projects/base64/build/base64)
test "$got" = "YWI="
got=$(printf 'h\303\251llo' | build/projects/utf8/build/utf8)
test "$got" = "1"
got=$(printf 'h\303llo' | build/projects/utf8/build/utf8)
test "$got" = "0"
for bad in '\355\240\200' '\300\200' '\364\220\200\200'; do
  got=$(printf "$bad" | build/projects/utf8/build/utf8)
  test "$got" = "0"
done
got=$(printf '\360\237\230\200\342\202\254' | build/projects/utf8/build/utf8)
test "$got" = "1"
grep -q "lemma_ended" build/projects/utf8/build/vocab_rfc3629_lemmas.thy
got=$(printf 'a' | build/projects/lemma/build/lemma)
test "$got" = "1"
grep -q "apply wf_induct" build/projects/lemma/build/vocab_cnt_lemmas.thy
grep -q "note c1 lemma_small" build/projects/lemma/build/vocab_cnt_lemmas.thy
grep -q "apply lemma_bound" build/projects/lemma/build/main_body.thy
grep -q "apply lemma_ended" build/projects/utf8/build/valid_body.thy
echo "projects: ok"
