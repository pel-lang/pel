#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel-prover -p pel
mkdir -p build
sh hol/modules.sh > build/modules.log 2>&1 &
modules=$!
guard="python3 -I hol/guard.py"
if ! wait $modules; then
  cat build/modules.log
  exit 1
fi
cat build/modules.log
for name in one two; do
  ./target/release/pel-cpu run pel_common_len build/modules/$name.bin
done
./target/release/pel-cpu sample 20 build/cpu.thy
mlib="--use build/modules/base.lib --use build/modules/arm.lib --use build/modules/machine.lib --use build/modules/decoding.lib"
for piece in $(python3 -I hol/pieces.py build/cpu.thy 40); do
  $guard ./target/release/pel-prover $mlib $piece --export ${piece%.thy}.holproof
done
PEL_MODEL="$(pwd)/build/modules" sh hol/projects.sh
