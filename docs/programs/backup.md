# Back up a B-tree through LZ4

Build the three Pel commands from the repository root.

```sh
pel build core/examples/btree_tool.pel btree --room state=8388608 \
  --room area=33554432 --room room=134217728 --out btree
pel build core/examples/lz4_tool.pel lz4 --room area=33554432 --out lz4
pel build core/examples/cmp.pel cmp --out cmp
```

Save the following as `backup.sh` beside the programs. Run it from that
directory with Bash. Keep the input unchanged for the whole run. Use a
trusted destination directory on a filesystem that supports hard links.
The comparison opens the two pipes through `/dev/fd`.

```bash
set -euo pipefail
umask 077
if [[ $# != 3 || ( $1 != save && $1 != restore ) ]]; then
    echo 'Run bash backup.sh save|restore INPUT OUTPUT' >&2
    exit 2
fi

output=$3
[[ $output == /* ]] || output=./$output
dir=${output%/*}/
work=$(mktemp -d "${dir}.backup.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/new"
result="$work/new/${output##*/}"

tree() {
    if ./btree "$@" 2>"$work/messages" && [[ ! -s "$work/messages" ]]; then
        return 0
    fi
    cat "$work/messages" >&2
    echo "btree $2 failed" >&2
    return 1
}

if [[ $1 == save ]]; then
    db=$2
    frame=$result
    tree "$db" dump | ./lz4 -z -B4 -BX > "$frame"
else
    frame=$2
    db=$result
    ./lz4 -d < "$frame" | tree "$db" restore
fi

tree "$db" check
if ! tree "$db" dump | {
    ./lz4 -d < "$frame" | ./cmp /dev/fd/3 /dev/fd/0
} 3<&0; then
    echo 'Backup comparison failed' >&2
    exit 1
fi
ln "$result" "$dir"
```

For example, start with a new store and choose unused output names.

```sh
./btree source.db put colour blue
bash backup.sh save source.db backup.lz4
bash backup.sh restore backup.lz4 copy.db
./btree copy.db get colour
```

The last command prints `blue`. The [B-tree](btree.md) dump preserves binary
keys and values. Each record, including its key, value and 12 bytes of
framing, must fit in the 128 MiB `room` above. [LZ4](lz4.md) uses 64 KiB
blocks with block and content checksums.

## When a pipe fails

A compressor can successfully encode the prefix it got from a failed dump.
A decoder can send **all** the records and the end marker before it discovers
a bad content checksum. In that case `restore` can commit and exit successfully
even though the decoder fails. Never pipe directly into the final database.
An incomplete B-tree archive itself fails without committing a prefix.

The script checks the status of every pipeline with `pipefail`. It also
treats a B-tree warning about falling back to an earlier commit as a failure.
It checks the database and uses [cmp](../../core/examples/cmp.pel) to compare
a fresh dump byte for byte with the decoded backup. The shell keeps the
dump on descriptor 3 while the decoder writes to the standard input of
`cmp`. Neither stream needs an uncompressed temporary file.

Only then does `ln` give the staged file its final name in the destination
directory. It fails if that name already exists. The exit trap removes
the private working directory. A crash or uncatchable signal can leave
a `.backup.*` directory behind. This script does not sync the directory
or guarantee durability across a power loss.

The [integration test](../../core/tests/backup_stream.py) runs the script
and all three Pel programs. The complete workflow has no proof.
