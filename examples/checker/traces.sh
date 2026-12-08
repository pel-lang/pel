#!/bin/sh
set -e
cd "$(dirname "$0")/../.."
t=prover/theories
out=build/checker_traces
exe=${1:-examples/checker/build/checker}
mkdir -p $out
go build -o target/release/pel-check hol/check.go
p=target/release/pel-prover
$p $t/bool.thy --export $out/b1.holproof not_not > /dev/null
$p $t/bool.thy --export $out/b0.holproof imp_cong > /dev/null
$p $t/bool.thy $t/num.thy --export $out/bn.holproof add_comm > /dev/null
$p $t/bool.thy $t/num.thy --export $out/b2.holproof add_assoc add_comm > /dev/null
$p $t/bool.thy $t/num.thy $t/tree.thy --export $out/b3.holproof add_comm > /dev/null
for f in b1 b0 bn b2 b3; do
  echo "$f ($(wc -c < $out/$f.holproof) bytes): $($exe < $out/$f.holproof) / $(target/release/pel-check $out/$f.holproof | head -1)"
done
python3 -I examples/checker/mutate.py $out/bn.holproof 7 300 $exe $out/m.holproof target/release/pel-check
python3 -I examples/checker/mutate.py $out/b1.holproof 3 300 $exe $out/m.holproof target/release/pel-check
