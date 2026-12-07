#!/bin/sh
set -e
cd "$(dirname "$0")/.."
root=$(pwd -P)
out=${1:-build/hl}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
docker run --rm --memory 4g --memory-swap 4g -v "$out:/work" -v "$root/hol/hl:/pel:ro" ubuntu:24.04 sh /pel/export.sh
ls -l "$out/art/all.list" "$out/art/SHA256SUMS"
