#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
case "$#,${1:-}" in
  0,) profile=release ;;
  1,--iterate) profile=iterate ;;
  *) echo 'usage: sh hol/tools.sh [--iterate]' >&2; exit 1 ;;
esac
bin=target/$profile
if [ "$profile" = release ]; then
  . ./hol/rustpaths.sh
fi
cargo build --profile "$profile" --locked --target-dir target -p pel -p pel-prover
go build -trimpath -o "$bin/pel-check" hol/check.go
go build -trimpath -o "$bin/pel-verify" hol/check.go hol/policy.go hol/abi.go hol/records.go hol/delivery.go hol/library.go hol/artifact.go
mkdir -p "$bin/linux-arm64"
GOOS=linux GOARCH=arm64 CGO_ENABLED=0 go build -trimpath -o "$bin/linux-arm64/pel-verify" hol/check.go hol/policy.go hol/abi.go hol/records.go hol/delivery.go hol/library.go hol/artifact.go
