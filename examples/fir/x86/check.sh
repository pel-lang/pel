#!/bin/sh
set -e
B=${1:-build/fir/build}
O=build/x86
mkdir -p $O
M=$(for d in $(ls -dt build/cache/model-*); do [ -f $d/pieces.uses ] && cmp -s $d/logic.thy prover/theories/logic.thy && echo $d && break; done)
uses=""
for u in $(cat $M/pieces.uses); do uses="$uses --use $u"; done
P=${PEL_PROVER:-./target/release/pel-prover}
python3 -I hol/guard.py $P $uses --save $O/x86.lib prover/theories/x86.thy --export $O/x86.holproof
python3 -I hol/guard.py $P $uses --use $O/x86.lib --save $O/x86std.lib prover/theories/x86std.thy --export $O/x86std.holproof
python3 -I hol/guard.py $P $uses --use $B/vocab_digits.lib --use $B/vocab_f64.lib --use $B/get64_face.lib --use $O/x86.lib --use $O/x86std.lib examples/fir/x86/get64.thy --export $O/get64.holproof
cc -arch x86_64 -O1 -o $O/run examples/fir/x86/run.c
$O/run
