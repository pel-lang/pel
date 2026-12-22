set -eu
cd "$(dirname "$0")/.."
. ./hol/rustpaths.sh
cargo build --release --locked --target-dir target -p pel-core -p pel-prover
sh core/check/build.sh --tools
