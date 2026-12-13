#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || go build -o target/release/pel-check hol/check.go
dirs=""
for d in build/modules build/projects build/cache/model-* build/cache/extension-* build/cache_slow/model-* build/cache_slow/extension-*; do
  if [ -d "$d" ]; then dirs="$dirs $d"; fi
done
python3 -I hol/checkall.py --go ./target/release/pel-check --py "${PEL_PY:-all}" --jobs "${PEL_JOBS:-4}" --log build/checkall/all $dirs
