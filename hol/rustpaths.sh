sysroot=$(rustc --print sysroot)
sep=$(printf '\037')
flags=${CARGO_ENCODED_RUSTFLAGS-}
if [ -z "${CARGO_ENCODED_RUSTFLAGS+x}" ] && [ -n "${RUSTFLAGS:-}" ]; then
  flags=$(printf '%s' "$RUSTFLAGS" | awk -v sep="$sep" '{for (i=1; i<=NF; i++) {printf "%s%s", s, $i; s=sep}}')
fi
export CARGO_ENCODED_RUSTFLAGS="${flags:+$flags$sep}--remap-path-prefix=$sysroot=/rustup"
