#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
t=prover/theories
out=${2:-build/checker_traces}
exe=${1:-examples/checker/build/checker}
bin=${3:-target/release}
mkdir -p "$out"
if [ "$#" -lt 3 ]; then go build -o "$bin/pel-check" hol/check.go; fi
p="$bin/pel-prover"
"$p" "$t/bool.thy" --export "$out/b1.holproof" not_not > /dev/null
"$p" "$t/bool.thy" --export "$out/b0.holproof" imp_cong > /dev/null
"$p" "$t/bool.thy" "$t/num.thy" --export "$out/bn.holproof" add_comm > /dev/null
"$p" "$t/bool.thy" "$t/num.thy" --export "$out/b2.holproof" add_assoc add_comm > /dev/null
"$p" "$t/bool.thy" "$t/num.thy" "$t/tree.thy" --export "$out/b3.holproof" add_comm > /dev/null
for f in b1 b0 bn b2 b3; do
  file="$out/$f.holproof"
  answer=$("$exe" < "$file")
  "$bin/pel-check" "$file" > "$out/$f.checked"
  count=$(sed -n '1s/^ok: \([0-9][0-9]*\) inference steps,.*/\1/p' "$out/$f.checked")
  printf '%s (%s bytes) %s, pel-check %s steps\n' "$f" "$(wc -c < "$file")" "$answer" "$count"
  [ -n "$count" ] && [ "$answer" = "accepted $count" ] || exit 1
done
python3 -I -B examples/checker/mutate.py "$out/bn.holproof" 7 300 "$exe" "$out/m.holproof" "$bin/pel-check"
python3 -I -B examples/checker/mutate.py "$out/b1.holproof" 3 300 "$exe" "$out/m.holproof" "$bin/pel-check"
