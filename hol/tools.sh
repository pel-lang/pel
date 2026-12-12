#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
cargo build --release --locked --target-dir target -p pel -p pel-prover
go build -trimpath -o target/release/pel-check hol/check.go
go build -trimpath -o target/release/pel-verify hol/check.go hol/policy.go hol/abi.go hol/delivery.go hol/library.go hol/artifact.go
mkdir -p target/release/linux-arm64
GOOS=linux GOARCH=arm64 CGO_ENABLED=0 go build -trimpath -o target/release/linux-arm64/pel-verify hol/check.go hol/policy.go hol/abi.go hol/delivery.go hol/library.go hol/artifact.go
