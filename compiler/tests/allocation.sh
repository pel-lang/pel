set -eu
cd "$(dirname "$0")/.."
p=${PEL_COMPILER:-../target/release/pel-compiler}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
for flags in "" "--ranges"; do
    for hooks in "" "--hooks"; do
        "$p" object $hooks $flags tests/allocation.pel -o "$dir/program.o"
        cc -std=c11 -O2 -fno-builtin -fvisibility=hidden -Wall -Wextra -Werror ${hooks:+-DHOOKED} tests/allocation.c "$dir/program.o" -o "$dir/test"
        "$dir/test"
    done
done
