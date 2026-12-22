set -eu
cd "$(dirname "$0")/.."
. ./hol/rustpaths.sh
cargo build --release --locked --target-dir target -p pel-core -p pel-prover
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cp hol/check.go hol/artifact.go core/check/receive.go "$dir/"
go build -trimpath -o target/release/pel-receive "$dir/check.go" "$dir/artifact.go" "$dir/receive.go"
