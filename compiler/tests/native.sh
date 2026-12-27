set -eu
cd "$(dirname "$0")/.."
p=../target/release/pel-compiler
compile_pel() {
    action=$1
    shift
    "$p" "$action" --abi "${PEL_ABI:-fields}" "$@"
}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cargo test --locked --offline
cargo build --locked --offline --release
sh tests/allocation.sh
for opt in 0 3; do
    compile_pel object --ranges --assume-inputs --opt "$opt" --import tests/xor.peli tests/xor.pel -o "$tmp/xor.o"
    cc -std=c11 -Wall -Wextra -Werror -O2 tests/xor.c "$tmp/xor.o" -o "$tmp/xor"
    "$tmp/xor"
    "$tmp/xor" left
    "$tmp/xor" right
    compile_pel object --select transcode transcode --import programs/frames/checksum.peli --hooks --ranges --assume-inputs --opt "$opt" programs/vector.pel programs/frames/*.pel -o "$tmp/packets.o"
    cc -std=c11 -Wall -Wextra -Werror -O2 tests/frames.c "$tmp/packets.o" -o "$tmp/packets"
    "$tmp/packets"
    compile_pel object --hooks --ranges --opt "$opt" programs/vector.pel programs/stable.pel programs/bytes.pel programs/sort.pel -o "$tmp/sort.o"
    cc -std=c11 -Wall -Wextra -Werror -O2 tests/sort.c "$tmp/sort.o" -o "$tmp/sort"
    "$tmp/sort"
    compile_pel object --hooks --opt "$opt" programs/vector.pel programs/catalog.pel programs/array.pel programs/starts.pel programs/reverse.pel tests/faults.pel tests/products.pel -o "$tmp/native.o"
    for flags in "" "--ranges"; do
        compile_pel object --hooks $flags --opt "$opt" tests/outcomes.pel -o "$tmp/outcomes.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/outcomes.c "$tmp/outcomes.o" -o "$tmp/outcomes"
        "$tmp/outcomes"
        compile_pel object $flags --opt "$opt" programs/parts.pel programs/arrange.pel programs/directory.pel -o "$tmp/parts.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/parts.c "$tmp/parts.o" -o "$tmp/parts"
        "$tmp/parts"
        compile_pel object $flags --opt "$opt" programs/parts.pel programs/stable.pel programs/reorder.pel -o "$tmp/reorder.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/reorder.c "$tmp/reorder.o" -o "$tmp/reorder"
        "$tmp/reorder"
        compile_pel object --hooks $flags --opt "$opt" programs/stable.pel programs/workspace.pel tests/workspace.pel -o "$tmp/workspace.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/workspace.c "$tmp/workspace.o" -o "$tmp/workspace"
        "$tmp/workspace"
        for sharing in "" "--share-brands"; do
            compile_pel object --hooks $flags $sharing --opt "$opt" programs/vector.pel programs/pool.pel programs/queue.pel programs/archive.pel programs/stripe.pel tests/brands.pel -o "$tmp/brands.o"
            cc -std=c11 -Wall -Wextra -Werror -O2 tests/brands.c "$tmp/brands.o" -o "$tmp/brands"
            "$tmp/brands"
        done
        compile_pel object --hooks $flags --opt "$opt" programs/vector.pel programs/sequence.pel programs/groups.pel tests/nested.pel -o "$tmp/nested.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/nested.c "$tmp/nested.o" -o "$tmp/nested"
        "$tmp/nested"
        compile_pel object --hooks $flags --opt "$opt" programs/vector.pel programs/sequence.pel tests/families.pel -o "$tmp/families.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/families.c "$tmp/families.o" -o "$tmp/families"
        "$tmp/families"
        compile_pel object --hooks $flags --opt "$opt" programs/vector.pel tests/transfer.pel -o "$tmp/transfer.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/transfer.c "$tmp/transfer.o" -o "$tmp/transfer"
        "$tmp/transfer"
        compile_pel object $flags --opt "$opt" tests/widths.pel -o "$tmp/widths.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/widths.c "$tmp/widths.o" -o "$tmp/widths"
        "$tmp/widths"
        compile_pel object $flags --opt "$opt" tests/values.pel -o "$tmp/values.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/values.c "$tmp/values.o" -o "$tmp/values"
        "$tmp/values"
        compile_pel object $flags --opt "$opt" tests/literals.pel -o "$tmp/literals.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/literals.c "$tmp/literals.o" -o "$tmp/literals"
        "$tmp/literals"
        compile_pel object $flags --opt "$opt" tests/bytes.pel -o "$tmp/bytes.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/bytes.c "$tmp/bytes.o" -o "$tmp/bytes"
        "$tmp/bytes"
        compile_pel object $flags --opt "$opt" programs/vector.pel tests/records.pel -o "$tmp/records.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/records.c "$tmp/records.o" -o "$tmp/records"
        "$tmp/records"
        compile_pel object $flags --opt "$opt" tests/boundary.pel -o "$tmp/boundary.o"
        cc -std=c11 -Wall -Wextra -Werror -O2 tests/boundary.c "$tmp/boundary.o" -o "$tmp/boundary"
        "$tmp/boundary"
    done
    for suite in faults products; do
        cc -std=c11 -Wall -Wextra -Werror -O2 "tests/$suite.c" "$tmp/native.o" -o "$tmp/run"
        "$tmp/run"
    done
    compile_pel exe --opt "$opt" programs/array.pel programs/reverse.pel --entry reverse -o "$tmp/reverse"
    printf "one\ntwo\nthree" | "$tmp/reverse" > "$tmp/actual"
    printf "three\ntwo\none\n" > "$tmp/expected"
    cmp "$tmp/actual" "$tmp/expected"
done
