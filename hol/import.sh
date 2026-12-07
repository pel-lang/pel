#!/bin/sh
set -e
cd "$(dirname "$0")/.."
out=build/modules
dir=$out/import
h=prover/theories/hl
bin=./target/release/pel-prover
mkdir -p $dir
python3 -I $h/corpus.py $dir > $dir/corpus.log
for f in bool arith unmapped; do cmp $h/$f.art $dir/$f.art; done
echo "import: corpus.py reproduces the articles"
printf 'import "%s" with "%s";\n' $h/unmapped.art $h/hol_light.int > $dir/unmapped.thy
if $bin --use $out/base.lib --use $out/hl.lib $dir/unmapped.thy --export $dir/unmapped.holproof > $dir/unmapped.log 2>&1; then
  echo "import: an article with an unmapped constant was let through"
  exit 1
fi
grep -q "unmapped constant DIV" $dir/unmapped.log
echo "import: refused: $(cat $dir/unmapped.log)"
awk 'BEGIN{done=0} /^appThm$/ && !done {print "trans"; done=1; next} {print}' $h/arith.art > $dir/flipped.art
cmp -s $h/arith.art $dir/flipped.art && { echo "import: nothing was flipped"; exit 1; }
sed "s#$h/arith.art#$dir/flipped.art#" prover/theories/hl.thy > $dir/flipped.thy
if $bin --use $out/base.lib $dir/flipped.thy --export $dir/flipped.holproof > $dir/flipped.log 2>&1; then
  echo "import: a corrupted article was let through"
  exit 1
fi
grep -q "trans: the middle terms differ" $dir/flipped.log
echo "import: refused by the kernel: $(cat $dir/flipped.log)"
files="$out/base.holproof $out/hl.holproof $out/hl_use.holproof"
python3 -I hol/guard.py ./target/release/pel-check $files > $dir/check.log
python3 -I hol/guard.py python3 -I hol/check.py $files > $dir/pycheck.log
for log in check pycheck; do
  grep -q "^ok: " $dir/$log.log
  grep -q "^hl_MULT_ASSOC: " $dir/$log.log
  grep -q "^hl_alt_mult_assoc: " $dir/$log.log
done
grep "^ok: \|^hl_" $dir/check.log
echo "import: ok"
