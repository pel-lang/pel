#!/bin/sh
set -eu
platform=host
if [ "${1:-}" = --linux-arm64 ]; then
  platform=linux-arm64
  shift
fi
if [ "$#" -ne 1 ] || [ -z "$1" ]; then
  echo "usage: sh hol/install.sh [--linux-arm64] NEW_DIRECTORY" >&2
  exit 1
fi
case "$1" in
  /*) dest=$1 ;;
  *) dest="$(pwd)/$1" ;;
esac
if [ -e "$dest" ] || [ -L "$dest" ]; then
  echo "installation needs a new directory at $dest" >&2
  exit 1
fi
cd "$(dirname "$0")/.."
if [ "$platform" = linux-arm64 ]; then
  sh hol/linux-tools.sh
  binaries=target/aarch64-unknown-linux-musl/release
  tools="pel pel-prover pel-check pel-verify"
else
  [ -n "${PEL_NOBUILD:-}" ] || sh hol/tools.sh
  binaries=target/release
  tools="pel pel-prover pel-cpu pel-check pel-verify"
fi
parent=$(dirname "$dest")
mkdir -p "$parent"
stage=$(mktemp -d "$parent/.pel-install.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
share="$stage/share/pel"
mkdir -p "$stage/bin"
for tool in $tools; do
  cp "$binaries/$tool" "$stage/bin/$tool"
done
if [ "$platform" = host ]; then
  mkdir -p "$share/linux-arm64"
  cp target/release/linux-arm64/pel-verify "$share/linux-arm64/"
fi
sh hol/share.sh "$share"
(
  cd "$stage"
  find bin share -type f | LC_ALL=C sort | xargs shasum -a 256 > SHA256SUMS
  shasum -a 256 -c SHA256SUMS > /dev/null
)
mv "$stage" "$dest"
trap - EXIT
printf 'Installed %s\n' "$dest"
