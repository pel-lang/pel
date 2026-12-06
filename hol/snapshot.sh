#!/bin/sh
set -e
cd "$(dirname "$0")/.."
cargo build -q --release -p pel -p pel-prover
go build -o target/release/pel-check hol/check.go
snap=build/snap
mkdir -p $snap/target/release
rsync -a --delete --exclude build --exclude target --exclude kernel --exclude .git ./ $snap/
cp target/release/pel target/release/pel-prover target/release/pel-cpu target/release/pel-check $snap/target/release/
cd $snap
PEL_NOBUILD=1 sh "$@"
