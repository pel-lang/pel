set -eu
cd "$(dirname "$0")/.."
missing=
need() {
  command -v "$1" > /dev/null 2>&1 || missing="$missing
  $1: $2"
}
need cargo "install Rust, https://rustup.rs"
need go "install Go 1.24 or later, https://go.dev/dl"
need cc "install a C compiler, on macOS with: xcode-select --install"
need python3 "install Python 3.10 or later"
if command -v python3 > /dev/null 2>&1 && ! python3 -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
  missing="$missing
  python3: version 3.10 or later is needed"
fi
if [ -n "$missing" ]; then
  echo "Pel needs these tools first:$missing" >&2
  exit 1
fi
case "$(uname -s) $(uname -m)" in
  "Darwin arm64" | "Linux aarch64" | "Linux arm64") ;;
  *) echo "note: Pel makes programs for ARM64 only, they do not run on this machine" >&2 ;;
esac
. ./hol/rustpaths.sh
cargo build --release --locked --target-dir target -p pel-core -p pel-prover -p pel-compiler
sh core/check/build.sh --tools
python3 -IB -m compileall -q -f --invalidation-mode checked-hash core/*.py core/check/*.py
python3 -IB core/switches.py --built
