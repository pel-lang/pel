#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
  echo "usage: sh hol/handoff_bad.sh TOOLS_BIN NEW_DIRECTORY" >&2
  exit 1
fi
bin=$1
work=$2
cd "$(dirname "$0")/.."
cases=examples/handoff_bad
if [ -e "$work" ]; then
  echo "$work exists" >&2
  exit 1
fi
mkdir -p "$work"
failed=0
while IFS="$(printf '\t')" read -r name message; do
  dir="$work/$name"
  mkdir -p "$dir/src"
  if [ -f "$cases/$name.toml" ]; then
    cp "$cases/$name.toml" "$dir/src/pel.toml"
  else
    printf 'path = "driver"\nexact = true\n' > "$dir/src/pel.toml"
  fi
  printf '{\n  "name": "handoffbad",\n  "version": "1.0.0",\n  "exports": ["bad"]\n}\n' > "$dir/src/pel.lib.json"
  for f in push_all append start_copy; do cp "examples/handoff/$f.pel" "$dir/src/$f.pel"; done
  cp "$cases/zero8.pel" "$dir/src/zero8.pel"
  cp "$cases/$name.pel" "$dir/src/bad.pel"
  if env PEL_CACHE="$dir/cache" PEL_JOBS=1 "$bin/pel" policy --lib "$dir/src" -o "$dir/policy.json" > "$dir/log.txt" 2>&1; then
    echo "accepted: $name"
    failed=1
  elif grep -qF "$message" "$dir/log.txt"; then
    if find "$dir/src/build" -name '*.holproof' 2>/dev/null | grep -q .; then
      echo "evidence left behind: $name"
      failed=1
    else
      echo "rejected: $name"
    fi
  else
    echo "wrong message: $name"
    cat "$dir/log.txt"
    failed=1
  fi
done < "$cases/expected.tsv"
exit $failed
