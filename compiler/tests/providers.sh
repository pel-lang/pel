set -eu
cd "$(dirname "$0")/.."
p=../target/release/pel-compiler
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for abi in fields mixed indirect; do
    for flags in "" "--share-brands --ranges"; do
        echo "ABI $abi $flags"
        "$p" object --hooks --abi "$abi" $flags \
            programs/parts.pel programs/arena.pel programs/heap.pel programs/push.pel programs/breadth.pel \
            programs/bounded.pel programs/dynamic.pel programs/pooled.pel tests/extents.pel tests/scoped.pel tests/provider_pairs.pel \
            -o "$tmp/program.o"
        for test in providers extents scoped provider_pairs; do
            cc -std=c11 -O2 -Wall -Wextra -Werror "tests/$test.c" "$tmp/program.o" -o "$tmp/$test"
            "$tmp/$test"
        done
    done
done
