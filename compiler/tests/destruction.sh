set -eu
ulimit -c 0
cd "$(dirname "$0")/.."
p=../target/release/pel-compiler
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case $(uname) in
    Darwin) shared=-dynamiclib ;;
    *) shared=-shared ;;
esac
for abi in fields mixed indirect; do
    for flags in "" "--ranges"; do
        echo "ABI $abi $flags"
        "$p" object --hooks --abi "$abi" $flags \
            programs/prefix.pel tests/spine.pel tests/grove.pel -o "$tmp/trees.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 -fPIC "$shared" tests/destruction.c "$tmp/trees.o" -o "$tmp/check.so"
        python3 tests/destruction.py "$tmp/check.so" --deep
    done
done
