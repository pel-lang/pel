#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
triple=aarch64-unknown-linux-musl
if [ "$(uname -s)" = Darwin ]; then
  sysroot=$(rustc --print sysroot)
  linker="$sysroot/lib/rustlib/aarch64-apple-darwin/bin/rust-lld"
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$linker"
  export DYLD_LIBRARY_PATH="$sysroot/lib${DYLD_LIBRARY_PATH:+:$DYLD_LIBRARY_PATH}"
fi
cargo build --release --locked --target-dir target --target "$triple" -p pel -p pel-prover --bin pel --bin pel-prover
out=target/$triple/release
export GOOS=linux GOARCH=arm64 CGO_ENABLED=0
go build -trimpath -o "$out/pel-check" hol/check.go
go build -trimpath -o "$out/pel-verify" hol/check.go hol/policy.go hol/abi.go hol/records.go hol/delivery.go hol/library.go hol/artifact.go
