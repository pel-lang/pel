#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel -p pel-prover
export PEL_CACHE="$(pwd)/build/cache"
project_jobs=${PEL_PROJECT_JOBS:-4}
case "$project_jobs" in
  0*|*[!0-9]*) echo "PEL_PROJECT_JOBS must be a positive integer" >&2; exit 1 ;;
esac
mkdir -p build/projects
mkdir -p build/checkall
touch build/checkall/projects.start
sh hol/project-build.sh upcase || { cat build/projects/upcase.out; exit 1; }
cat build/projects/upcase.out
projects="add reverse copy sum relay job task marks tally frames records given_struct
given_value onevariant boolfield depth walk twobuf pingpong threebuf round part split marks2
window pair twice stash both fan mix arena pieces named trusted given
given_whole given_calls three threeparts bare plain last count utf8 lemma unequal base64
unbase64 bsearch flip peak private fill reads ifread evmix gather generic distinct
freq member rld prooffn tlv upto cursor tokens shapes strides branchcall flow
bounds nonlin bank steps exact_copy exact_loose exact_count exact_upcase firsttab given_ext given_signed"
failed=0
printf '%s\n' $projects | xargs -P "$project_jobs" -n 1 sh hol/project-build.sh || failed=1
for name in $projects; do
  cat "build/projects/$name.out"
done
[ $failed = 0 ] || exit 1
for pn in $projects; do
  PEL_FRESH=0 ./target/release/pel door build/projects/${pn##*:} --all > build/projects/${pn##*:}.door.log 2>&1 || { cat build/projects/${pn##*:}.door.log; exit 1; }
done
python3 -I hol/doors.py $(for pn in $projects; do echo build/projects/${pn##*:}; done)
echo "doors: ok"
check_project_certificates() {
  C=build/projects/certs
  rm -rf $C
  mkdir -p $C
  cp examples/count/*.* $C/
  PEL_PROOF_CACHE_MB=0 ./target/release/pel build $C > $C.log 2>&1 || { cat $C.log; exit 1; }
  searched="main meets its contract: searched: [1-9][0-9]* labels, replayed: 0"
  replayed="main meets its contract: searched: 0 labels, replayed: [1-9]"
  grep -q "$searched" $C.log || { cat $C.log; exit 1; }
  test -s $C/build/main.cert
  cp $C/build/main_body.holproof $C.original
  PEL_FRESH=1 ./target/release/pel build $C > $C.fresh.log 2>&1 || { cat $C.fresh.log; exit 1; }
  grep -q "$searched" $C.fresh.log || { cat $C.fresh.log; exit 1; }
  cmp $C.original $C/build/main_body.holproof
  for step in reuse damaged repaired; do
    if [ "$step" = damaged ]; then
      sed 's/^\([^ ]*\) .*/\1 u:nofact 1 1 1/' $C/build/main.cert > $C/build/main.cert.bad
      grep -q 'u:nofact' $C/build/main.cert.bad
      mv $C/build/main.cert.bad $C/build/main.cert
      expected="$searched"
    else
      expected="$replayed"
    fi
    rm $C/build/main_body.holproof
    PEL_FRESH=0 PEL_PROOF_CACHE_MB=0 ./target/release/pel build $C > $C.$step.log 2>&1 || { cat $C.$step.log; exit 1; }
    grep -q "$expected" $C.$step.log || { cat $C.$step.log; exit 1; }
    test -s $C/build/main_body.holproof
  done
  echo "certificates: ok"
}
lane_a1() {
python3 -I hol/values.py $(for pn in $projects; do echo build/projects/${pn##*:}; done)
rm -rf build/projects/values_bad
mkdir -p build/projects/values_bad/build
cp build/projects/given_value/*.pel* build/projects/values_bad/
cp build/projects/given_value/build/*_face.thy build/projects/values_bad/build/
if python3 -I hol/values.py build/projects/values_bad > build/projects/values_bad.log 2>&1; then
  echo "a function with a struct and no value form was let through"
  exit 1
fi
grep -q "set has a struct or an enum in its signature and no pel_set_vspec_same" build/projects/values_bad.log
python3 -I hol/links.py build/projects/upcase $(for pn in $projects; do echo build/projects/${pn##*:}; done)
./target/release/pel goal build/projects/upcase main 13.after_body > build/projects/goal.log 2>&1
sh -c "$(sed -n 's/^-- Check this file:  //p' build/projects/upcase/main.13.after_body.goal.thy)" >> build/projects/goal.log 2>&1 || { cat build/projects/goal.log; exit 1; }
O=build/projects/onelabel
rm -rf $O
mkdir -p $O
cp examples/onelabel/main.pel examples/onelabel/same.peli $O/
if ./target/release/pel build $O > $O.log 2>&1; then
  echo "onelabel passed without the proof of its label"
  exit 1
fi
grep -q "pel goal $O main 13.assert" $O.log || { cat $O.log; exit 1; }
python3 -I -c "import json,sys; l=[x for x in json.load(open(sys.argv[1]))['labels'] if x['label']=='11.lemma.one']; sys.exit(0 if l and l[0]['status']=='proved' else 1)" $O/build/main.link.json || { echo "the call of a lemma with a forall premise on a slice was not proved by the generator"; exit 1; }
PEL_ADMIT=1 ./target/release/pel build $O > $O.admit.log 2>&1 || true
grep -q '"status": "admitted"' $O/build/main.link.json
./target/release/pel goal $O main 13.assert > $O.goal.log 2>&1 || { cat $O.goal.log; exit 1; }
cp examples/onelabel/main.13.assert.proof $O/
./target/release/pel goal $O main 13.assert main.13.assert.proof >> $O.goal.log 2>&1 || { cat $O.goal.log; exit 1; }
grep -q "passes" $O.goal.log
printf 'repeat { simp [update_at, update_same] }\nhave z "0 <= 1" { { arith } | { simp [] } }\napply lemma_cnt_id\n' > $O/slow.proof
./target/release/pel goal $O main 13.assert slow.proof > $O.slow.log 2>&1 || { cat $O.slow.log; exit 1; }
if PEL_GIVEN_STEPS=5 ./target/release/pel goal $O main 13.assert slow.proof > $O.slow.log 2>&1; then
  echo "a given proof ran past the budget of its search steps"
  exit 1
fi
grep -q "slow.proof line 2: arith: ran out of its budget in a given proof (5 units of work" $O.slow.log || { cat $O.slow.log; exit 1; }
echo '13.assert = "main.13.assert.proof"' > $O/main.labels
./target/release/pel build $O > $O.log 2>&1 || { cat $O.log; exit 1; }
grep -q '"status": "given"' $O/build/main.link.json
got=$(printf 'xyz' | $O/build/onelabel)
test "$got" = "x"
PEL_FRESH=0 ./target/release/pel build $O > $O.again.log 2>&1 || { cat $O.again.log; exit 1; }
grep -q "main meets its contract (unchanged)" $O.again.log
printf 'repeat { simp [update_at, update_same] }\nsimp []\narith\n' > $O/bad.proof
echo '13.assert = "bad.proof" for "main.13.assert.goal.thy"' > $O/main.labels
if ./target/release/pel build $O > $O.bad.log 2>&1; then
  echo "a wrong proof of a label was accepted"
  exit 1
fi
grep -q "the proof of label 13.assert of main does not pass" $O.bad.log || { cat $O.bad.log; exit 1; }
grep -q "bad.proof line 3: arith" $O.bad.log || { cat $O.bad.log; exit 1; }
printf '13.assert = "main.13.assert.proof"\n12.assert = "main.13.assert.proof" for "main.13.assert.goal.thy"\n' > $O/main.labels
if ./target/release/pel build $O > $O.none.log 2>&1; then
  echo "a proof of a label that does not exist was accepted"
  exit 1
fi
grep -q "main has no label 12.assert" $O.none.log || { cat $O.none.log; exit 1; }
echo '13.assert = "main.13.assert.proof"' > $O/main.labels
sed 's/o\[k\] == s\[k\]/s[k] == o[k]/' examples/onelabel/same.peli > $O/same.peli
grep -q "s\[k\] == o\[k\]" $O/same.peli
if ./target/release/pel build $O > $O.stale.log 2>&1; then
  echo "a stale proof of a label was accepted"
  exit 1
fi
grep -q "the proof of label 13.assert of main is stale" $O.stale.log || { cat $O.stale.log; exit 1; }
grep -q "^      + " $O.stale.log || { cat $O.stale.log; exit 1; }
test ! -e "$O/build/main_body.holproof"
python3 -I hol/links.py $O
echo "labels: ok"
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
got=$(printf 'hi' | build/projects/cursor/build/cursor)
test "$got" = "h"
got=$(printf '12+3*45' | build/projects/tokens/build/tokens)
test "$got" = "N+N*N"
got=$(printf '' | build/projects/tokens/build/tokens)
test "$got" = ""
got=$(printf 'a1234567890b' | build/projects/tokens/build/tokens)
test "$got" = "aNNb"
got=$(printf '' | build/projects/shapes/build/shapes)
test "$got" = "Y"
got=$(printf 'ab' | build/projects/branchcall/build/branchcall)
test "$got" = "YA1"
got=$(printf '' | build/projects/branchcall/build/branchcall)
test "$got" = "NA1"
got=$(printf 'ab cd!x' | build/projects/flow/build/flow)
test "$got" = "212"
got=$(printf 'a#b' | build/projects/flow/build/flow)
test "$got" = "381"
got=$(printf '' | build/projects/flow/build/flow)
test "$got" = "050"
for b in brk cont; do
  rm -rf build/projects/flow_$b
  mkdir -p build/projects/flow_$b
  cp examples/flow_bad/$b.pel build/projects/flow_$b/main.pel
  if ./target/release/pel build build/projects/flow_$b > build/projects/flow_$b.log 2>&1; then
    echo "a wrong loop exit was accepted: $b"
    exit 1
  fi
done
grep -q "the ensures of main at this return" build/projects/flow_brk.log || { cat build/projects/flow_brk.log; exit 1; }
grep -q "the loop invariant after the body, or the measure" build/projects/flow_cont.log || { cat build/projects/flow_cont.log; exit 1; }
rm -rf build/projects/tokens_ref
mkdir -p build/projects/tokens_ref
cp examples/tokens/*.* build/projects/tokens_ref/
sed 's/next(&mut c)/next(\&c)/' examples/tokens/main.pel > build/projects/tokens_ref/main.pel
if ./target/release/pel build build/projects/tokens_ref > build/projects/tokens_ref.log 2>&1; then
  echo "&c was accepted where the callee takes &mut"
  exit 1
fi
grep -q "next takes argument 1 as &mut; write &mut c" build/projects/tokens_ref.log || { cat build/projects/tokens_ref.log; exit 1; }
got=$(printf 'x' | build/projects/records/build/records)
test "$got" = "J"
for f in width height grow step pick; do grep -q "pel_${f}_vspec_same" build/projects/records/build/${f}_shape.thy; done
got=$(printf 'abc' | build/projects/given_struct/build/given_struct)
test "$got" = "B"
grep -q "theorem pel_add_vaccepted:" build/projects/given_struct/build/add_body.thy
grep -q "meets f q n pel_add_writes pel_add_vspec" build/projects/given_struct/build/add_body.thy
grep -q "theorem pel_bump_vaccepted:" build/projects/given_struct/build/bump_body.thy
PEL_FRESH=0 ./target/release/pel door build/projects/given_struct add > build/projects/given_struct.goal.log 2>&1
grep -q "lift_z pel_add_vspec" build/projects/given_struct/add.goal.thy
grep -q "rep_Acc U V (r 0) (r 1) v_a" build/projects/given_struct/add.goal.thy
rm -rf build/projects/given_struct_bad
mkdir -p build/projects/given_struct_bad
cp examples/given_struct/*.* build/projects/given_struct_bad/
sed 's/(Cons (Movz 10 1)/(Cons (Movz 10 0)/' examples/given_struct/add.code > build/projects/given_struct_bad/add.code
grep -q "^Cons (Movz 4 0) (Cons (Movz 10 0)" build/projects/given_struct_bad/add.code
if ./target/release/pel build build/projects/given_struct_bad > build/projects/given_struct_bad.log 2>&1; then
  echo "a given proof was accepted for code that writes the wrong field"
  exit 1
fi
grep -q "the given proof of add does not pass" build/projects/given_struct_bad.log
got=$(printf 'abc' | build/projects/given_ext/build/given_ext)
test "$got" = "-"
grep -q "Ext (Dp3 1 0 0 0 0 1 2)" build/projects/given_ext/build/madd_code.thy
rm -rf build/projects/given_ext_bad
mkdir -p build/projects/given_ext_bad
cp examples/given_ext/*.* build/projects/given_ext_bad/
sed 's/Dp3 1 0 0 0 0 1 2/Dp3 1 0 1 0 0 1 2/' examples/given_ext/madd.code > build/projects/given_ext_bad/madd.code
grep -q "Dp3 1 0 1 0 0 1 2" build/projects/given_ext_bad/madd.code
if ./target/release/pel build build/projects/given_ext_bad > build/projects/given_ext_bad.log 2>&1; then
  echo "a given proof was accepted for msub in place of madd"
  exit 1
fi
grep -q "the given proof of madd does not pass" build/projects/given_ext_bad.log
got=$(printf 'x' | build/projects/given_signed/build/given_signed)
test "$got" = "AB"
grep -q "Ext (Csel 1 0 0 0 0 1 10)" build/projects/given_signed/build/smax_code.thy
rm -rf build/projects/given_signed_bad
mkdir -p build/projects/given_signed_bad
cp examples/given_signed/*.* build/projects/given_signed_bad/
sed 's/Csel 1 0 0 0 0 1 10/Csel 1 0 0 0 0 1 11/' examples/given_signed/smax.code > build/projects/given_signed_bad/smax.code
grep -q "Csel 1 0 0 0 0 1 11" build/projects/given_signed_bad/smax.code
if ./target/release/pel build build/projects/given_signed_bad > build/projects/given_signed_bad.log 2>&1; then
  echo "a given proof was accepted for csel lt in place of csel ge"
  exit 1
fi
grep -q "the given proof of smax does not pass" build/projects/given_signed_bad.log
got=$(printf 'x' | build/projects/given_value/build/given_value)
test "$got" = "B"
grep -q "theorem pel_set_vpro:" build/projects/given_value/build/set_body.thy
grep -q "theorem pel_grow_vpro:" build/projects/given_value/build/grow_body.thy
grep -q "meets f q n pel_grow_writes pel_grow_vspec" build/projects/given_value/build/grow_body.thy
rm -rf build/projects/given_value_bad
mkdir -p build/projects/given_value_bad
cp examples/given_value/*.* build/projects/given_value_bad/
sed 's/(Addi 11 11 1)/(Addi 11 11 2)/' examples/given_value/grow.code > build/projects/given_value_bad/grow.code
grep -q "(Addi 11 11 2)" build/projects/given_value_bad/grow.code
if ./target/release/pel build build/projects/given_value_bad > build/projects/given_value_bad.log 2>&1; then
  echo "a given proof was accepted for a loop that adds the wrong amount"
  exit 1
fi
grep -q "the given proof of grow does not pass" build/projects/given_value_bad.log
got=$(printf 'x' | build/projects/boolfield/build/boolfield)
test "$got" = "B"
for f in flip big; do grep -q "theorem pel_${f}_vspec_same" build/projects/boolfield/build/${f}_shape.thy; done
got=$(printf 'x' | build/projects/onevariant/build/onevariant)
test "$got" = "A"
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
if ./target/release/pel build build/projects/wrong > build/projects/wrong.log 2>&1; then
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
rm -rf build/projects/moved
mkdir -p build/projects/moved
cp examples/records/*.* build/projects/moved/
./target/release/pel approve build/projects/moved --all > build/projects/moved.log 2>&1
grep -q "value.rep_Rect " build/projects/moved/approved.lock
grep -q "width.value.spec " build/projects/moved/approved.lock
sed 's/struct Pt { x: u32, y: u32 }/struct Pt { y: u32, x: u32 }/' examples/records/types.peli > build/projects/moved/types.peli
grep -q "Pt { y: u32" build/projects/moved/types.peli
if ./target/release/pel build build/projects/moved > build/projects/moved.log 2>&1; then
  echo "a changed struct was built without approval"
  exit 1
fi
grep -q "value or layout of a struct or enum (spec_Pt_x) changed" build/projects/moved.log
if grep -q "proving" build/projects/moved.log; then
  echo "a changed struct was refused only after proving"
  exit 1
fi
grep -q "contracts: match build/projects/count/approved.lock" build/projects/count.out
grep -q "contracts: not under approval" build/projects/upcase.out
check_project_certificates
}
lane_a2() {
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
if ./target/release/pel build build/projects/forged > build/projects/forged.log 2>&1; then
  echo "given code that its proof does not cover was accepted"
  exit 1
fi
grep -q "could not prove that copy meets its contract" build/projects/forged.log
rm -rf build/projects/forged2
mkdir -p build/projects/forged2
cp examples/given/main.pel examples/given/copy.pel examples/given/copy.proof examples/given/copy.lemmas build/projects/forged2/
sed 's/Addi 5 5 1/Addi 5 5 2/' examples/given/copy.code > build/projects/forged2/copy.code
grep -q "Addi 5 5 2" build/projects/forged2/copy.code
if ./target/release/pel build build/projects/forged2 > build/projects/forged2.log 2>&1; then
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
if ./target/release/pel build build/projects/forged3 > build/projects/forged3.log 2>&1; then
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
if ./target/release/pel build build/projects/forged4 > build/projects/forged4.log 2>&1; then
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
if ./target/release/pel build build/projects/reg31 > build/projects/reg31.log 2>&1; then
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
cp examples/reads/*.pel examples/reads/*.thy build/projects/loopread/
sed -i.bak 's/reads at most 3 times/reads at most 6 times/' build/projects/loopread/main.pel
rm -f build/projects/loopread/main.pel.bak
printf 'pub fn twice(a: &mut [u8], b: &mut [u8]) -> (r: usize)\n    requires a.len() <= 1048576, b.len() <= 1048576\n    ensures r <= a.len() + b.len()\n    free r, a, b\n    reads at most a.len() + 1 times, at most a.len() + b.len() bytes\n{\n    let x = fill(b);\n    let mut i: usize = 0;\n    while i < a.len()\n        invariant i <= a.len(), x <= b.len(), read.len() <= x + i\n        decreases a.len() - i\n    {\n        let y = fill(&mut a[i..i + 1]);\n        i = i + 1;\n    }\n    return x;\n}\n' > build/projects/loopread/twice.pel
grep -q "while i < a.len()" build/projects/loopread/twice.pel
grep -q "reads at most 6 times" build/projects/loopread/main.pel
if ! ./target/release/pel build build/projects/loopread > build/projects/loopread.log 2>&1; then
  cat build/projects/loopread.log
  echo "a call that reads inside a loop was refused"
  exit 1
fi
grep -q "compiled, with events: twice, main" build/projects/loopread.log
grep -q "theorem: program_traces" build/projects/loopread.log
grep -q "apply evloop" build/projects/loopread/build/twice_body.thy
grep -q "compiled, with events: gather, main" build/projects/gather.out
grep -q "theorem: program_traces" build/projects/gather.out
grep -q "apply evloop" build/projects/gather/build/gather_body.thy
rm -rf build/projects/earlyread
mkdir -p build/projects/earlyread
cp examples/reads/*.pel examples/reads/*.thy build/projects/earlyread/
printf 'pub fn twice(a: &mut [u8], b: &mut [u8]) -> (r: usize)\n    requires a.len() <= 1048576, b.len() <= 1048576\n    ensures\n        r <= a.len() + b.len(),\n        r == read.len(),\n    free a, b\n    reads at most 2 times, at most a.len() + b.len() bytes\n{\n    if a.len() == 0 {\n        return 0;\n    }\n    let x = fill(a);\n    if x == 0 {\n        return x;\n    }\n    let y = fill(b);\n    return x + y;\n}\n' > build/projects/earlyread/twice.pel
grep -q "return 0;" build/projects/earlyread/twice.pel
if ! ./target/release/pel build build/projects/earlyread > build/projects/earlyread.log 2>&1; then
  cat build/projects/earlyread.log
  echo "a reader that returns before it reads was refused"
  exit 1
fi
grep -q "compiled, with events: twice, main" build/projects/earlyread.log
rm -rf build/projects/matchread
mkdir -p build/projects/matchread
cp examples/reads/*.pel examples/reads/*.thy build/projects/matchread/
printf 'enum Pick { A(usize), B }\n' > build/projects/matchread/types.peli
printf 'pub fn twice(a: &mut [u8], b: &mut [u8]) -> (r: usize)\n    requires a.len() <= 1048576, b.len() <= 1048576\n    ensures r <= a.len() + b.len(), r == read.len()\n    free a, b\n    reads at most 2 times, at most a.len() + b.len() bytes\n{\n    let p = Pick::A(1);\n    match p {\n        A(k) => {\n            let x = fill(a);\n            return x;\n        }\n        B => {\n            let y = fill(b);\n            return y;\n        }\n    }\n}\n' > build/projects/matchread/twice.pel
grep -q "match p" build/projects/matchread/twice.pel
if ! ./target/release/pel build build/projects/matchread > build/projects/matchread.log 2>&1; then
  cat build/projects/matchread.log
  echo "a call that reads inside a match was refused"
  exit 1
fi
grep -q "compiled, with events: twice, main" build/projects/matchread.log
grep -q "theorem: program_traces" build/projects/matchread.log
rm -rf build/projects/condread
mkdir -p build/projects/condread
cp examples/reads/*.pel examples/reads/*.thy build/projects/condread/
printf 'pub fn twice(a: &mut [u8], b: &mut [u8]) -> (r: usize)\n    requires a.len() <= 1048576, b.len() <= 1048576\n    ensures r <= a.len() + b.len(), r == read.len()\n    reads at most 2 times, at most a.len() + b.len() bytes\n{\n    let mut i: usize = 0;\n    while fill(a) > 0 && i < 1\n        invariant i <= 1\n        decreases 1 - i\n    {\n        i = i + 1;\n    }\n    return 0;\n}\n' > build/projects/condread/twice.pel
grep -q "while fill(a)" build/projects/condread/twice.pel
if ./target/release/pel build build/projects/condread > build/projects/condread.log 2>&1; then
  echo "a call that reads inside a loop condition was accepted"
  exit 1
fi
grep -q "twice calls fill, which reads, inside the condition of an if or a loop" build/projects/condread.log
if grep -q "proving" build/projects/condread.log; then
  echo "a call that reads inside a loop condition was refused only after proving"
  exit 1
fi
rm -rf build/projects/readinv
mkdir -p build/projects/readinv
cp examples/copy/*.* build/projects/readinv/
python3 -I - build/projects/readinv/copy.pel <<'PYEOF'
import sys
p = sys.argv[1]
s = open(p).read()
i = s.index("invariant")
s = s[:i] + "invariant read.len() == 0,\n            " + s[i + len("invariant"):]
open(p, "w").write(s)
PYEOF
grep -q "read.len() == 0" build/projects/readinv/copy.pel
if ./target/release/pel build build/projects/readinv > build/projects/readinv.log 2>&1; then
  echo "read in the invariant of a function that does not read was accepted"
  exit 1
fi
grep -q "read is not a slice" build/projects/readinv.log
if grep -q "proving" build/projects/readinv.log; then
  echo "read in the invariant of a function that does not read was refused only after proving"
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
printf 'pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)\n    requires out.len() == 1048576\n    ensures r <= 4, r == read.len(), forall j in 4..out.len(): out[j] == old(out)[j]\n    free out\n    reads at most 1 time, at most 4 bytes\n{\n    let k = fill(&mut out[0..4]);\n    let n: u64 = 3;\n    let s = sumto(n);\n    return k;\n}\n' > build/projects/evrec/main.pel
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
if [ -n "$PEL_LINUX_KERNEL" ]; then
  python3 -I -B hol/linux.py --projects build/projects
  echo "linux: ok (local ARM64 guest)"
elif command -v docker > /dev/null 2>&1 && docker image inspect "$image" > /dev/null 2>&1; then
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
  got=$( (sleep 2; printf 'q\n'; sleep 1; printf '\004'; sleep 1; printf 'ab\n'; sleep 1; printf 'cd\n'; sleep 1; printf 'ef\n'; sleep 1; printf '\004'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/gather/build:/w:ro" "$image" script -qec "stty -echo; /w/gather.linux" /dev/null | tr -d '\r\000')
  test "$got" = "$(printf 'ab\ncd\nef')"
  got=$( (sleep 2; printf 'q\n'; sleep 1; printf '\004'; sleep 1; printf 'abcdefghij\n'; sleep 1; printf 'klmnopqrst\n'; sleep 2) | docker run --rm -i --network none -v "$(pwd)/build/projects/gather/build:/w:ro" "$image" script -qec "stty -echo; /w/gather.linux" /dev/null | tr -d '\r\000')
  test "$got" = "$(printf 'abcdefghij\nklmno')"
  echo "linux: ok"
else
  if [ "$PEL_REQUIRE_LINUX" = 1 ]; then
    echo "linux: set PEL_LINUX_KERNEL or run Docker with $image available" >&2
    exit 1
  fi
  echo "linux: skipped (no local kernel or docker image $image)"
fi
rm -rf build/projects/longpart
mkdir -p build/projects/longpart
cp examples/named/copy.pel examples/named/main.pel build/projects/longpart/
sed 's/s\[2\.\.4\]/s[2..9]/' examples/named/swap2.pel > build/projects/longpart/swap2.pel
grep -q "s\[2..9\]" build/projects/longpart/swap2.pel
if ./target/release/pel build build/projects/longpart > build/projects/longpart.log 2>&1; then
  echo "a named part past the end of its slice was accepted"
  exit 1
fi
grep -q "line 11: this assert" build/projects/longpart.log
rm -rf build/projects/clash
mkdir -p build/projects/clash
cp examples/pair/fill2.pel build/projects/clash/
sed 's/out\[0..2\]/out[0..3]/' examples/pair/main.pel > build/projects/clash/main.pel
grep -q "out\[0..3\]" build/projects/clash/main.pel
if ./target/release/pel build build/projects/clash > build/projects/clash.log 2>&1; then
  echo "two written parts that overlap were accepted"
  exit 1
fi
grep -q "the requires of fill2 at this call" build/projects/clash.log
rm -rf build/projects/overlap
mkdir -p build/projects/overlap
cp examples/split/copy.pel build/projects/overlap/
sed 's/out\[2..4\]/out[1..3]/' examples/split/main.pel > build/projects/overlap/main.pel
grep -q "out\[1..3\]" build/projects/overlap/main.pel
if ./target/release/pel build build/projects/overlap > build/projects/overlap.log 2>&1; then
  echo "two parts that overlap were accepted"
  exit 1
fi
grep -q "the requires of copy at this call" build/projects/overlap.log
rm -rf build/projects/smallarray
mkdir -p build/projects/smallarray
cp examples/relay/copy_n.pel build/projects/smallarray/
sed 's/let mut tmp: \[u8; 32\];/let mut tmp: [u8; 16];/' examples/relay/main.pel > build/projects/smallarray/main.pel
grep -q "u8; 16" build/projects/smallarray/main.pel
if ./target/release/pel build build/projects/smallarray > build/projects/smallarray.log 2>&1; then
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
if ./target/release/pel build build/projects/badhint > build/projects/badhint.log 2>&1; then
  echo "a false hint was accepted"
  exit 1
fi
grep -q "could not prove" build/projects/badhint.log
mkdir -p build/projects/bad
sed 's/c <= 122 {/c <= 123 {/' examples/upcase/main.pel > build/projects/bad/main.pel
if ./target/release/pel build build/projects/bad > build/projects/bad.log 2>&1; then
  echo "a wrong program was accepted"
  exit 1
fi
grep -q "could not prove that main meets its contract" build/projects/bad.log
mkdir -p build/projects/badassert
sed 's/i = i + 1;/assert out[i] == input[i];\
        i = i + 1;/' examples/upcase/main.pel > build/projects/badassert/main.pel
grep -q "assert out" build/projects/badassert/main.pel
if ./target/release/pel build build/projects/badassert > build/projects/badassert.log 2>&1; then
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
for s in '' a ab abc hello 'any carnal pleasure.' 'h\303\251llo\000\377!'; do
  enc=$(printf "$s" | build/projects/base64/build/base64)
  got=$(printf "$enc" | build/projects/unbase64/build/unbase64 | od -An -tx1 | tr -d ' \n')
  want=$(printf "$s" | od -An -tx1 | tr -d ' \n')
  test "$got" = "$want" || { echo "unbase64 of base64 of $s gave $got"; exit 1; }
done
got=$(printf 'aGVsbG8' | build/projects/unbase64/build/unbase64 | od -An -tx1 | tr -d ' \n')
test "$got" = ""
echo "round trip: ok"
}
lane_l() {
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
got=$(printf 'bab' | build/projects/distinct/build/distinct | od -An -tu1 -j97 -N3 | tr -d ' \n')
test "$got" = "110"
got=$(printf 'bab' | build/projects/distinct/build/distinct | wc -c | tr -d ' ')
test "$got" = "256"
got=$(printf 'abc' | build/projects/generic/build/generic | od -An -c | tr -d ' \n')
test "$got" = 'A\0\0\0\0\0'
grep -q "contracts: match build/projects/generic/approved.lock" build/projects/generic.out
grep -q "contracts: match build/projects/distinct/approved.lock" build/projects/distinct.out
grep -q "datatype 'a spec_List = spec_List_Nil" build/projects/generic/build/vocab_lists.thy
grep -q "datatype ('a, 'b) spec_Pair" build/projects/generic/build/vocab_lists.thy
grep -q "apply spec_List_induct" build/projects/generic/build/vocab_lists_lemmas.thy
grep -q "set_insert" build/projects/distinct/build/vocab_sets.thy
grep -q "^type.List " build/projects/generic/approved.lock
grep -q "^base.specs.set_insert " build/projects/distinct/approved.lock
got=$(printf 'abca' | build/projects/freq/build/freq | od -An -tu1 -j97 -N3 | tr -d ' \n')
test "$got" = "211"
got=$(printf 'ab\ncd' | build/projects/member/build/member | od -An -tu1 | tr -d ' \n')
test "$got" = "1"
got=$(printf 'abcd' | build/projects/member/build/member | od -An -tu1 | tr -d ' \n')
test "$got" = "0"
got=$(printf '\003a\001b\000c\002d' | build/projects/rld/build/rld)
test "$got" = "aaabdd"
got=$(printf '\002\005\011\001\007\003' | build/projects/tlv/build/tlv | od -An -tu1 | tr -s ' \n' ' ')
test "$got" = " 9 7 "
got=$(printf '\003abc\000\002zy' | build/projects/tlv/build/tlv | od -An -tu1 | tr -s ' \n' ' ')
test "$got" = " 99 0 122 "
got=$(printf '3' | build/projects/bank/build/bank)
test "$got" = ">D"
got=$(printf '3x9' | build/projects/bank/build/bank | od -An -tu1 | tr -s ' \n' ' ')
test "$got" = " 54 76 "
got=$(printf '99999999' | build/projects/bank/build/bank | od -An -tu1 | tr -s ' \n' ' ')
test "$got" = " 2 128 "
got=$(printf 'ab\ncd' | build/projects/upto/build/upto)
test "$got" = "ab"
got=$(printf 'abcd' | build/projects/upto/build/upto)
test "$got" = "abcd"
got=$(printf 'aabbx' | build/projects/strides/build/strides)
test "$got" = "2540"
got=$(printf 'abba' | build/projects/strides/build/strides)
test "$got" = "0441"
got=$(printf 'aabbx' | build/projects/bounds/build/bounds)
test "$got" = "2202"
got=$(printf '\003abcd' | build/projects/bounds/build/bounds)
test "$got" = "0242"
got=$(printf 'x' | build/projects/nonlin/build/nonlin)
test "$got" = "2893"
got=$(printf 'abc' | build/projects/prooffn/build/prooffn | wc -c | tr -d ' ')
test "$got" = "6"
grep -q "theorem lemma_two: ((1 + 1) = 2)" build/projects/prooffn/build/vocab_lists_more.thy
grep -q "theorem lemma_app_len2: !(v_a:('A spec_List)) (v_b" build/projects/prooffn/build/vocab_lists_more.thy
test "$(grep -c "apply spec_List_induct" build/projects/prooffn/build/vocab_lists_more.thy)" = "2"
grep -q "apply lemma_len_bytes" build/projects/prooffn/build/main_body.thy
names="distinct generic freq member rld prooffn tlv upto strides nonlin"
printf '%s\n' $names | xargs -P "$project_jobs" -n 1 sh hol/project-build.sh --logic
for name in $names; do
  test -s build/projects/$name.logic.tsv
  if grep -q "	fails	\|	skipped	" build/projects/$name.logic.tsv; then
    echo "the logic stage does not prove every obligation of $name"
    grep "	fails	\|	skipped	" build/projects/$name.logic.tsv
    exit 1
  fi
done
rm -f build/projects/bounds.logic.tsv
PEL_LOGIC=$(pwd)/build/projects/bounds.logic.tsv PEL_LOGIC_ONLY=1 ./target/release/pel build build/projects/bounds > build/projects/bounds.logic.out 2>&1 || { cat build/projects/bounds.logic.out; exit 1; }
for f in pairs skip mid last; do
  grep -q "^bounds	$f	.*	close" build/projects/bounds.logic.tsv
  if grep "^bounds	$f	" build/projects/bounds.logic.tsv | grep -q "	fails	\|	skipped	"; then
    echo "the logic stage does not prove every obligation of bounds $f"
    exit 1
  fi
done
echo "logic: ok"
B=build/projects/bounds_bad
rm -rf $B
mkdir -p $B
cp examples/bounds_bad/*.pel $B/
if ./target/release/pel build $B > $B.log 2>&1; then
  echo "three times the length of a slice was let through"
  exit 1
fi
grep -q "WMUL (s.len()) 3" $B.log || { cat $B.log; exit 1; }
grep -q "a slice holds at most 2^63 - 1 bytes" $B.log || { cat $B.log; exit 1; }
grep -q "this result fits in 64 bits (false when len_s = " $B.log || { cat $B.log; exit 1; }
B=build/projects/nonlin_bad
rm -rf $B
mkdir -p $B
cp examples/nonlin_bad/*.pel $B/
if ./target/release/pel build $B > $B.log 2>&1; then
  echo "a false product bound was let through"
  exit 1
fi
grep -q "could not show: a \* b <= a" $B.log || { cat $B.log; exit 1; }
grep -q "note: the example takes a product of two unknowns as one more unknown" $B.log || { cat $B.log; exit 1; }
rm -rf build/projects/generic_changed
mkdir -p build/projects/generic_changed
cp examples/generic/*.* build/projects/generic_changed/
sed 's/List::Cons(x, xs) => len(xs) + 1/List::Cons(x, xs) => len(xs) + 2/' examples/generic/lists.peli > build/projects/generic_changed/lists.peli
grep -q "len(xs) + 2" build/projects/generic_changed/lists.peli
if ./target/release/pel build build/projects/generic_changed > build/projects/generic_changed.log 2>&1; then
  echo "a changed generic spec fn was built without approval"
  exit 1
fi
grep -q "spec fn len, its defining equations (spec_len_raw) changed" build/projects/generic_changed.log
}
lane_c() {
refuse() {
  rm -rf build/projects/generic_$1
  mkdir -p build/projects/generic_$1
  cp examples/generic/lists.peli build/projects/generic_$1/
  cp examples/generic_bad/$1.pel build/projects/generic_$1/main.pel
  if ./target/release/pel build build/projects/generic_$1 > build/projects/generic_$1.log 2>&1; then
    echo "a wrong generic program was accepted: $1"
    exit 1
  fi
  grep -qF "$2" build/projects/generic_$1.log || { cat build/projects/generic_$1.log; exit 1; }
}
refuse instance "argument 1 of total is a List<nat>, where a List<List<nat>> is wanted"
refuse structural "a call of spin to itself that does not pass a part of l named in the pattern"
refuse positive "Bad::B holds fn(Bad) -> nat, which has Bad inside; a spec type may hold itself only directly"
refuse param "the body of twist is a Pair<B, A>, where a Pair<A, B> is wanted"
refuse unused "the type parameter A of Tag is used by no variant"
refuse arith "a side of + is a A, where a nat is wanted"
refuse code "sets, maps, Seq values and functions are for specifications only"
sep() {
  rm -rf build/projects/sep_$1
  mkdir -p build/projects/sep_$1
  cp examples/$1/*.* build/projects/sep_$1/
  PEL_LOGIC=sep python3 -I hol/guard.py ./target/release/pel build build/projects/sep_$1 > build/projects/sep_$1.out 2>&1 || { cat build/projects/sep_$1.out; exit 1; }
}
sep count
sep copy
sep reverse
grep -q "theorem: program_serves" build/projects/sep_count.out
got=$(printf 'hello' | build/projects/sep_copy/build/sep_copy)
test "$got" = "hello"
got=$(printf 'abc123' | build/projects/sep_reverse/build/sep_reverse)
test "$got" = "321cba"
for p in count:main copy:copy reverse:main; do
  n=${p%%:*}
  f=${p##*:}
  a=$(sed -n "/^theorem pel_${f}_contract:/,/^proof/p" build/projects/$n/build/${f}_body.thy)
  b=$(sed -n "/^theorem pel_${f}_contract:/,/^proof/p" build/projects/sep_$n/build/${f}_body.thy)
  test -n "$a" && test "$a" = "$b" || { echo "sep: the contract of $f in $n differs between the two paths"; exit 1; }
  grep -q "^theorem pel_${f}_tri:" build/projects/sep_$n/build/${f}_body.thy || { echo "sep: $f in $n was not proved on the separation path"; exit 1; }
  if grep -q "^theorem pel_${f}_tri:" build/projects/$n/build/${f}_body.thy; then echo "sep: the old path used the separation proof"; exit 1; fi
done
echo "sep: count, copy and reverse proved by symbolic execution, same contracts"
O=build/projects/sep_bad
rm -rf $O
mkdir -p $O
cp examples/sep_bad/*.pel $O/
if PEL_LOGIC=sep ./target/release/pel build $O > $O.log 2>&1; then
  echo "sep: a wrong loop invariant was let through"
  exit 1
fi
grep -q "pel could not prove that copy meets its contract" $O.log || { cat $O.log; exit 1; }
grep -q "the postcondition does not follow at the return" $O.log || { cat $O.log; exit 1; }
echo "sep: a wrong loop invariant is refused"
rf() {
  rm -rf build/projects/rf_$1
  mkdir -p build/projects/rf_$1
  cp examples/$2/*.* build/projects/rf_$1/
  env PEL_LOGIC=sep PEL_REFLECT=1 PEL_REFLECT_MIN=0 $3 python3 -I hol/guard.py ./target/release/pel build build/projects/rf_$1 > build/projects/rf_$1.out 2>&1 || { cat build/projects/rf_$1.out; exit 1; }
}
rf count count
rf copy copy
rf reverse reverse
grep -q "theorem: program_serves" build/projects/rf_count.out
got=$(printf 'hello' | build/projects/rf_copy/build/rf_copy)
test "$got" = "hello"
got=$(printf 'abc123' | build/projects/rf_reverse/build/rf_reverse)
test "$got" = "321cba"
for p in count:main copy:copy reverse:main; do
  n=${p%%:*}
  f=${p##*:}
  a=$(sed -n "/^theorem pel_${f}_contract:/,/^proof/p" build/projects/$n/build/${f}_body.thy)
  b=$(sed -n "/^theorem pel_${f}_contract:/,/^proof/p" build/projects/rf_$n/build/${f}_body.thy)
  test -n "$a" && test "$a" = "$b" || { echo "reflect: the contract of $f in $n differs between the two paths"; exit 1; }
  grep -q "reflect \[pel_${f}\]" build/projects/rf_$n/build/${f}_body.thy || { echo "reflect: $f in $n was not proved by reflection"; exit 1; }
  if grep -q "falls back" build/projects/rf_$n.out; then cat build/projects/rf_$n.out; exit 1; fi
done
echo "reflect: count, copy and reverse proved by the verified executor, same contracts"
rf split count PEL_REFLECT_FUEL=3
grep -q "main: separation logic" build/projects/rf_split.out || { cat build/projects/rf_split.out; exit 1; }
if grep -q "falls back" build/projects/rf_split.out; then cat build/projects/rf_split.out; exit 1; fi
rf fall count PEL_REFLECT_FUEL=0
grep -q "main: reflect: falls back to symex at q: no step is taken at q + 0" build/projects/rf_fall.out || { cat build/projects/rf_fall.out; exit 1; }
grep -q "main: separation logic" build/projects/rf_fall.out || { cat build/projects/rf_fall.out; exit 1; }
echo "reflect: a block split in runs of 3 steps, and a fallback with its reason"
rm -rf build/projects/rf_short
mkdir -p build/projects/rf_short
cp examples/count/*.* build/projects/rf_short/
PEL_LOGIC=sep PEL_REFLECT=1 python3 -I hol/guard.py ./target/release/pel build build/projects/rf_short > build/projects/rf_short.out 2>&1 || { cat build/projects/rf_short.out; exit 1; }
grep -q "main: separation logic" build/projects/rf_short.out || { cat build/projects/rf_short.out; exit 1; }
if grep -q "reflect \[pel_main\]" build/projects/rf_short/build/main_body.thy; then echo "reflect: a function below PEL_REFLECT_MIN was reflected"; exit 1; fi
echo "reflect: a short function stays on symex"
O=build/projects/rf_bad
rm -rf $O
mkdir -p $O
cp examples/sep_bad/*.pel $O/
if PEL_LOGIC=sep PEL_REFLECT=1 PEL_REFLECT_MIN=0 ./target/release/pel build $O > $O.log 2>&1; then
  echo "reflect: a wrong loop invariant was let through"
  exit 1
fi
grep -q "reflect \[pel_copy\]" $O/build/copy_body_sep.thy || { echo "reflect: sep_bad was not tried by reflection"; exit 1; }
grep -q "the postcondition does not follow at the return" $O.log || { cat $O.log; exit 1; }
echo "reflect: a wrong loop invariant is refused"
}
lane_d() {
newpath() {
  if [ -d build/projects/new_$1/build ]; then mv build/projects/new_$1/build build/projects/new_$1.keep; fi
  rm -rf build/projects/new_$1
  mkdir -p build/projects/new_$1
  if [ -d build/projects/new_$1.keep ]; then mv build/projects/new_$1.keep build/projects/new_$1/build; fi
  cp examples/$1/*.* build/projects/new_$1/
  printf 'path = "new"\n' >> build/projects/new_$1/pel.toml
  python3 -I hol/guard.py ./target/release/pel build build/projects/new_$1 > build/projects/new_$1.out 2>&1 || { cat build/projects/new_$1.out; exit 1; }
  if grep -q "no proof on the new path" build/projects/new_$1.out; then cat build/projects/new_$1.out; exit 1; fi
}
many() {
  while [ $# -gt 0 ]; do
    batch=""
    k=0
    while [ $# -gt 0 ] && [ $k -lt "$project_jobs" ]; do batch="$batch $1"; shift; k=$((k+1)); done
    pp=""
    for p in $batch; do ( newpath $p ) > build/projects/new_$p.lane 2>&1 & pp="$pp $!"; done
    f=0
    for q in $pp; do wait $q || f=1; done
    for p in $batch; do cat build/projects/new_$p.lane; done
    [ $f = 0 ] || exit 1
  done
}
many copy reverse job given_calls fill joins unequal bare lemma peak generic distinct freq prooffn exact_upcase given_ext upcase relay marks frames given_struct given_value onevariant boolfield twobuf split window pair twice stash both fan mix arena pieces named three threeparts private ret_loop if_fact keep_local call_expr slot_assert lemma_var chain_fact
grep -q "work: driver" build/projects/new_joins.out || { cat build/projects/new_joins.out; exit 1; }
grep -q "work: separation logic" build/projects/new_joins.out || { cat build/projects/new_joins.out; exit 1; }
echo "path = new: copy, reverse, job, given_calls, fill and joins proved on the new path only"
grep -q "main: driver" build/projects/new_unequal.out || { echo "unequal: main was not proved by the driver"; exit 1; }
grep -q "have cutl" build/projects/new_bare/build/main_body.thy || { echo "bare: main was proved without a loop cut"; exit 1; }
echo "path = new: unequal (a loop in a caller) and bare (two loops in a row) proved on the new path only"
echo "path = new: lemma, peak, generic, distinct, freq, prooffn, exact_upcase, given_ext and upcase proved on the new path only"
echo "path = new: sub-slices, stack locals and call results proved on the new path only"
for e in ret_loop if_fact keep_local call_expr slot_assert lemma_var chain_fact; do
  grep -q "proved and linked" build/projects/new_$e.out || { cat build/projects/new_$e.out; exit 1; }
done
grep -q "put: driver" build/projects/new_ret_loop.out || { echo "ret_loop: put was not proved by the driver"; exit 1; }
O=build/projects/new_ret_loop_join
rm -rf "$O"
mkdir -p "$O"
cp build/projects/new_ret_loop/*.* "$O/"
PEL_JOIN=all PEL_FAST=1 python3 -I hol/guard.py ./target/release/pel build "$O" > "$O.out" 2>&1 || { cat "$O.out"; exit 1; }
grep -q "put: driver" "$O.out" && grep -q "paths_meet" "$O/build/put.link.json" || { echo "ret_loop: put was proved without the join after its returns"; exit 1; }
cmp build/projects/new_ret_loop/build/program.bin "$O/build/program.bin"
grep -q "two: driver" build/projects/new_if_fact.out || { echo "if_fact: two was not proved by the driver"; exit 1; }
grep -q "twice: driver" build/projects/new_chain_fact.out || { echo "chain_fact: twice was not proved by the driver"; exit 1; }
echo "path = new: ret_loop (returns in a loop after lemmas and calls), if_fact (a fact of one arm of an if), keep_local, call_expr, slot_assert, lemma_var, chain_fact (a lemma over every heap in between, an assert under the hypothesis of the contract) proved on the new path only"
O=build/projects/new_bsearch
rm -rf $O
mkdir -p $O
cp examples/bsearch/*.* $O/
printf 'path = "new"\n' >> $O/pel.toml
if python3 -I hol/guard.py ./target/release/pel build $O > $O.log 2>&1; then
  echo "path = new: bsearch has no new-path proof but was built"
  exit 1
fi
grep -q "main: error: no proof on the new path (" $O.log || { cat $O.log; exit 1; }
grep -q "PEL_OLD=0: 1 function(s) have no proof on the new path" $O.log || { cat $O.log; exit 1; }
echo "path = new: a function without a new-path proof is an error with its reason"
}
lane_e() {
pin() {
  rm -rf build/projects/$1
  mkdir -p build/projects/$1
  cp examples/$2/*.* build/projects/$1/
  ./target/release/pel build build/projects/$1 > build/projects/$1.log 2>&1 || { cat build/projects/$1.log; exit 1; }
  ./target/release/pel approve build/projects/$1 > build/projects/$1.approve.log 2>&1 || { cat build/projects/$1.approve.log; exit 1; }
}
worse() {
  if ./target/release/pel build build/projects/$1 > build/projects/$1.worse.log 2>&1; then
    echo "pinned facts: $2 was built without approval"
    exit 1
  fi
  grep -qF "$3" build/projects/$1.worse.log || { cat build/projects/$1.worse.log; exit 1; }
  grep -q "run .pel approve" build/projects/$1.worse.log
}
P=build/projects/pin_frame
pin pin_frame relay
grep -q "^main.proved.stack " $P/approved.lock
sed 's/\[u8; 32\]/[u8; 48]/' examples/relay/main.pel > $P/main.pel
grep -q "u8; 48" $P/main.pel
worse pin_frame "a bigger frame" "main.proved.stack got worse: stack <= 144 (approved: stack <= 128)"
./target/release/pel approve $P > $P.approve.log 2>&1
cp examples/relay/main.pel $P/main.pel
./target/release/pel build $P > $P.better.log 2>&1 || { cat $P.better.log; exit 1; }
grep -q "better: main.proved.stack: stack <= 128 (was stack <= 144)" $P.better.log
grep -A1 "^main.proved.stack " $P/approved.text | grep -q "^stack <= 128 (pel_main_stack: "
./target/release/pel build $P > $P.same.log 2>&1 || { cat $P.same.log; exit 1; }
if grep -q "better:\|pinned:" $P.same.log; then echo "pinned facts: an unchanged build changed the lock"; exit 1; fi
P=build/projects/pin_steps
pin pin_steps steps
grep -q "steps <= ((6 \* (r 1)) + 8) (pel_copy_steps_at_most: " $P/approved.text
sed 's/within 6 \* src.len() + 8 steps/within 7 * src.len() + 8 steps/' examples/steps/copy.pel > $P/copy.pel
grep -q "within 7" $P/copy.pel
worse pin_steps "a larger step bound" "copy.proved.steps got worse: steps <= ((7 * (r 1)) + 8) (approved: steps <= ((6 * (r 1)) + 8))"
P=build/projects/pin_given
pin pin_given given_calls
sed -e 's/96 + 16/96 + 32/g' -e 's/Subsp 112/Subsp 128/' -e 's/Addsp 112/Addsp 128/' -e 's/ 4 16)/ 4 32)/g' -e 's/"pel_mid_spec" "16"/"pel_mid_spec" "32"/' examples/given_calls/mid.thy > $P/mid.thy
sed 's/stack 112/stack 128/' examples/given_calls/mid.pel > $P/mid.pel
grep -q "Subsp 128" $P/mid.thy
worse pin_given "given code with a larger frame" "mid.proved.footprint got worse: writes dst; stack <= 128 (approved: writes dst; stack <= 112)"
grep -q "mid.proved.stack got worse: stack <= 128 (approved: stack <= 112)" $P.worse.log
P=build/projects/pin_exact
rm -rf $P
mkdir -p $P
cp examples/exact_copy/copy.pel $P/
sed 's/^        forall j in input.len()..out.len(): out\[j\] == old(out)\[j\],/    free out[r..]/' examples/copy/main.pel > $P/main.pel
grep -q "free out\[r..\]" $P/main.pel
./target/release/pel build $P > $P.log 2>&1 || { cat $P.log; exit 1; }
./target/release/pel approve $P > $P.approve.log 2>&1 || { cat $P.approve.log; exit 1; }
grep -A1 "^copy.exact.dst " $P/approved.text | grep -q "^all (pel_copy_unique_dst: "
grep -v "src.len()..dst.len()" examples/exact_copy/copy.pel > $P/copy.pel
worse pin_exact "a contract that is not exact any more" "copy.exact.dst got worse: below the result (approved: all)"
P=build/projects/pin_writes
rm -rf $P
mkdir -p $P
cp examples/exact_copy/copy.pel $P/
sed 's/^        forall j in input.len()..out.len(): out\[j\] == old(out)\[j\],/    free out[r..]/' examples/copy/main.pel > $P/main.pel
grep -q "free out\[r..\]" $P/main.pel
./target/release/pel build $P > $P.log 2>&1 || { cat $P.log; exit 1; }
./target/release/pel approve $P > $P.approve.log 2>&1 || { cat $P.approve.log; exit 1; }
grep -A1 "^copy.proved.writes_dst " $P/approved.text | grep -q "^only dst\[0..src.len()\] (pel_copy_keeps_dst_0: "
grep -A1 "^main.proved.writes_out " $P/approved.text | grep -q "^all of out (no theorem narrows it)"
grep -A1 "^copy.proved.steps " $P/approved.text | grep -q "^steps <= ((2 + 5) + (5 \* (r 1))) (pel_copy_steps: "
sed -e 's/forall j in src.len()..dst.len()/forall j in src.len() + 1..dst.len()/' -e 's/^    return src.len();/    if src.len() < dst.len() { dst[src.len()] = 0; } return src.len();/' examples/exact_copy/copy.pel > $P/copy.pel
grep -q "dst\[src.len()\] = 0" $P/copy.pel
worse pin_writes "code that writes beyond the pinned range" "copy.proved.writes_dst got worse: only dst[0..(src.len() + 1)] (approved: only dst[0..src.len()])"
sed 's/^        dst\[i\] = src\[i\];/        dst[i] = src[i]; dst[i] = src[i];/' examples/exact_copy/copy.pel > $P/copy.pel
grep -q "dst\[i\] = src\[i\]; dst" $P/copy.pel
worse pin_writes "compiled code with a longer loop" "copy.proved.steps got worse: steps <= ((2 + 7) + (7 * (r 1))) (approved: steps <= ((2 + 5) + (5 * (r 1))))"
if grep -q "copy.proved.writes_dst got worse" $P.worse.log; then echo "pinned facts: the same range was reported worse"; exit 1; fi
for pn in $projects; do
  case ${pn##*:} in bare|plain) continue;; esac
  grep -q "exact mode: every result and every written byte is fixed or marked free" build/projects/${pn##*:}.out || { echo "${pn##*:} was not built in exact mode"; cat build/projects/${pn##*:}.out; exit 1; }
done
grep -qF "loose mode: 2 place(s) left open by the contracts (pel.toml: exact = false)" build/projects/bare.out || { cat build/projects/bare.out; exit 1; }
grep -qF "loose mode: 1 place(s) left open by the contracts (pel.toml: exact = false)" build/projects/plain.out || { cat build/projects/plain.out; exit 1; }
grep -q '"fixed": "below the free mark"' build/projects/exact_loose/build/copy.freedom.json
L=build/projects/loose_bad
rm -rf $L
mkdir -p $L
cp examples/exact_loose/*.* $L/
grep -v "free dst" examples/exact_loose/copy.pel > $L/copy.pel
test ! -f $L/pel.toml
if ./target/release/pel build $L > $L.log 2>&1; then
  echo "exact mode (the default): a contract that leaves bytes open was accepted without a free mark"
  exit 1
fi
grep -qF "exact mode: uniqueness unproved for 1 place(s)" $L.log || { cat $L.log; exit 1; }
grep -qF "copy.pel:1: copy: could not prove uniqueness of dst[r..]" $L.log || { cat $L.log; exit 1; }
grep -qF "pub fn copy(src: &[u8], dst: &mut [u8]) -> (r: usize)" $L.log
grep -qF "forall j in r..dst.len(): dst[j] == old(dst)[j]" $L.log
grep -qF "free dst[r..]" $L.log
grep -qF "exact = false in pel.toml" $L.log
printf 'exact = false\n' > $L/pel.toml
./target/release/pel build $L > $L.off.log 2>&1 || { cat $L.off.log; exit 1; }
grep -qF "loose mode: 1 place(s) left open by the contracts (pel.toml: exact = false)" $L.off.log || { cat $L.off.log; exit 1; }
PEL_EXACT=1 ./target/release/pel build $L > $L.env.log 2>&1 && { echo "PEL_EXACT=1 did not turn exact mode on"; exit 1; }
grep -qF "exact mode: uniqueness unproved for 1 place(s)" $L.env.log
printf 'exact = true\n' > $L/pel.toml
PEL_EXACT=0 ./target/release/pel build $L > $L.env0.log 2>&1 || { cat $L.env0.log; exit 1; }
grep -qF "loose mode: 1 place(s) left open by the contracts (PEL_EXACT=0)" $L.env0.log
printf 'exact = maybe\n' > $L/pel.toml
if ./target/release/pel build $L > $L.odd.log 2>&1; then
  echo "an odd exact value in pel.toml was taken"
  exit 1
fi
grep -qF "pel.toml:1: exact = maybe: write exact = true or exact = false" $L.odd.log || { cat $L.odd.log; exit 1; }
if grep -q "proving" $L.odd.log; then
  echo "an odd exact value was refused only after proving"
  exit 1
fi
echo "pinned facts: ok"
}
lane_f() {
both() {
  rm -rf build/projects/$1_slow
  mkdir -p build/projects/$1_slow
  cp examples/$1/*.* build/projects/$1_slow/
  PEL_MODEL= PEL_COMPUTE=0 PEL_CACHE="$(pwd)/build/cache_slow" python3 -I hol/guard.py ./target/release/pel build build/projects/$1_slow > build/projects/$1_slow.out 2>&1 || { cat build/projects/$1_slow.out; exit 1; }
  for f in build/projects/$1/build/*.lib; do
    grep -v '^reads \|^read ' "$f" > build/projects/$1_slow.a || true
    grep -v '^reads \|^read ' build/projects/$1_slow/build/$(basename "$f") > build/projects/$1_slow.b || true
    cmp build/projects/$1_slow.a build/projects/$1_slow.b || { echo "$f differs"; exit 1; }
  done
  echo "compute: $1 has the same statements with and without compute"
}
rm -rf build/cache_slow
both copy
both upcase
fast_model=$(dirname "$(grep '/base.lib$' build/projects/copy/build/main_face.uses | head -1)")
test -s "$fast_model/base.lib"
for f in build/cache_slow/model-*/*.lib; do
  grep -v '^reads \|^read ' "$f" > build/projects/model_slow.a || true
  grep -v '^reads \|^read ' "$fast_model/$(basename "$f")" > build/projects/model_slow.b || true
  cmp build/projects/model_slow.a build/projects/model_slow.b || { echo "$f differs"; exit 1; }
done
echo "compute: the model has the same statements with and without compute"
}
lane_h() {
PEL_NOBUILD=1 sh hol/heap.sh
}
lane_x() {
  xs="cells chacha20 chacha20_neon derive fir hilbert json regions session share"
  rm -f build/projects/check_failed
  for e in $xs; do echo $e; done | xargs -P ${PEL_XJOBS:-3} -I{} sh -c 'sh examples/{}/check.sh > build/projects/check_{}.log 2>&1 || echo {} >> build/projects/check_failed'
  for e in $xs; do tail -n 3 build/projects/check_$e.log; done
  [ ! -f build/projects/check_failed ] || { for e in $(cat build/projects/check_failed); do echo "== check.sh of $e failed"; cat build/projects/check_$e.log; done; exit 1; }
  echo "examples: cells, chacha20 (with constant time), chacha20_neon, derive, fir, hilbert, json, regions, session, share pass their own checks"
}
lanes="a1 a2 l c d e f h x"
lp=""
for x in $lanes; do
  ( export PEL_JOBS="${PEL_JOBS:-2}"; lane_$x ) > build/projects/lane_$x.log 2>&1 &
  lp="$lp $!:$x"
done
lf=""
for q in $lp; do
  wait ${q%%:*} || lf="$lf ${q##*:}"
done
for x in $lanes; do cat build/projects/lane_$x.log; done
[ -z "$lf" ] || { echo "failed lanes:$lf"; exit 1; }
python3 -I hol/freedom.py $(for pn in $projects; do echo build/projects/${pn##*:}; done) > build/projects/freedom.md
tail -n 1 build/projects/freedom.md
python3 -I hol/roundtrip.py --quiet examples/upcase build/projects/upcase/build $(for pn in $projects; do echo examples/${pn##*:} build/projects/${pn##*:}/build; done)
python3 -I hol/roundtrip.py --quiet --attack examples/upcase build/projects/upcase/build $(for pn in $projects; do echo examples/${pn##*:} build/projects/${pn##*:}/build; done)
replay_projects() {
  set -- build/projects
  for d in build/cache/model-* build/cache/extension-* build/cache_slow/model-* build/cache_slow/extension-*; do
    if [ -d "$d" ]; then set -- "$@" "$d"; fi
  done
  python3 -I hol/checkall.py --go ./target/release/pel-check --py upcase,add --since build/checkall/projects.start --log build/checkall/projects "$@"
}
if [ "${1:-}" = "--separate-budget" ]; then
  replay_projects
  echo "projects: hol/release.py runs the budget check after the parallel suites"
elif [ "${PEL_OVERLAP_PROOFS:-}" = 1 ]; then
  replay_projects > build/checkall/projects.log 2>&1 &
  replay=$!
  failed=0
  python3 -I hol/budget.py || failed=1
  wait "$replay" || failed=1
  cat build/checkall/projects.log
  [ "$failed" = 0 ] || exit 1
else
  python3 -I hol/budget.py
  replay_projects
fi
echo "projects: ok"
