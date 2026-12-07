#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel-prover
[ -n "$PEL_NOBUILD" ] || go build -o target/release/pel-check hol/check.go
art=build/hl/art
[ -f $art/all.list ] || { echo "hl: no exports in $art: run sh hol/hl_export.sh once"; exit 1; }
out=build/modules
log=build/hl/replay
t=prover/theories
bin=./target/release/pel-prover
mkdir -p $out $log build/checkall
touch build/checkall/hl.start
if [ ! -f $out/base.lib ]; then
  python3 -I hol/guard.py $bin --save $out/base.lib $t/bool.thy $t/num.thy $t/tree.thy $t/arith.thy $t/pel.thy $t/borrow.thy $t/seq.thy $t/specs.thy --export $out/base.holproof > $log/base.log
fi
prove() {
  name=$1; uses=$2; show=$3
  flags=""
  for lib in $uses; do flags="$flags --use $out/$lib.lib"; done
  echo "$flags" | sed 's/--use//g' | tr ' ' '\n' | sed '/^$/d' > $out/$name.uses
  python3 -I hol/guard.py /usr/bin/time -l $bin $flags --save $out/$name.lib $t/$name.thy --export $out/$name.holproof $show > $log/$name.log 2>&1 || { cat $log/$name.log; exit 1; }
  grep "theorems in" $log/$name.log
}
prove hl_bridge "base" bridge_add
prove hl_core "base hl_bridge" hl_ADD_SYM
grep "^import \|^refused" $log/hl_core.log
grep "maximum resident set size\|^guard" $log/hl_core.log
prove hl_transfer "base hl_bridge hl_core" hl_div_eq
prove hl_demo "base hl_bridge hl_core hl_transfer" hl_hard_bit_field
prove hl_arith "base hl_bridge" hl_ADD_SYM
ls -l $out/hl_core.lib $out/hl_core.holproof
du -sh $art
files="$out/base.holproof $out/hl_bridge.holproof $out/hl_arith.holproof"
python3 -I hol/guard.py ./target/release/pel-check $files > $log/check.log 2>&1
python3 -I hol/guard.py python3 -I hol/check.py $files > $log/pycheck.log 2>&1
for f in check pycheck; do
  grep -q "^axioms: eta, infinity, select$" $log/$f.log
  grep "^file $out/hl_arith\|^ok: \|^axioms: \|^guard" $log/$f.log
done
python3 -I hol/checkall.py --go ./target/release/pel-check --py "${PEL_HL_PY:-hl_arith}" --since build/checkall/hl.start --log build/checkall/hl $out
grep "^file .*hl_core\|^axioms" build/checkall/hl/go*.log
echo "hl: ok"
