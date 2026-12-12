#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mode=build
if [ "$1" = "--logic" ]; then
  mode=logic
  shift
fi
case "$1" in
  ""|*[!a-zA-Z0-9_]*) exit 1 ;;
esac
out="build/projects/$1"
if [ "$mode" = logic ]; then
  rm -f "$out.logic.tsv"
  PEL_LOGIC="$(pwd)/$out.logic.tsv" PEL_LOGIC_ONLY=1 ./target/release/pel build "$out" > "$out.logic.out" 2>&1 || {
    cat "$out.logic.out"
    exit 1
  }
  exit 0
fi
mkdir -p "$out"
rm -f "$out"/*.pel "$out"/*.peli "$out"/*.hints "$out"/*.tests
cp "examples/$1"/*.* "$out/"
python3 -I hol/guard.py ./target/release/pel build "$out" > "$out.out" 2>&1
