set -eu
from=$1 each=$2 jobs=$3
out=$(mktemp -d)
top=$(cd "$(dirname "$0")/../.." && pwd)
x=$top/core/examples
used="$x/net_wire.pel $x/net_bytes.pel $x/net_link.pel $x/tcp_state.pel $x/tcp.pel $x/tcp_input.pel"
for f in $(sed -n 's/^pub fn \([a-z_0-9]*\).*/\1/p' "$x/net.pel"); do
  "$top/target/release/pel-core" select "$x/net.pel" "$f" "$out/$f" $used
  "$top/target/release/pel-core" compile "$out/$f/chosen.pel" "$out/$f.out"
  "$top/target/release/pel-receive" --object "$([ "$(uname)" = Darwin ] && echo macos || echo linux)" "$f" < "$out/$f.out/body.bin" > "$out/$f.o"
done
python3 "$top/core/tests/rules.py" "$x/net_wire.pel" "$x/net_link.pel" "$x/tcp_state.pel" > "$out/rules.h"
cc -O2 -I"$out" "$top/core/tests/tcp.c" "$out"/*.o -o "$out/tcp"
i=0
while [ $i -lt "$jobs" ]; do
  a=$((from + i * each))
  ("$out/tcp" $a $((a + each - 1)) > "$out/log$i" 2>&1 || echo "failed $a" >> "$out/log$i") &
  i=$((i + 1))
done
wait
cat "$out"/log* | grep 'seed \|ended with\|^stream\|^host' | cut -c1-240; cat "$out"/log* | awk '/ runs, /{r += $1; p += $3; b += $5; q += $7} END{print r " runs, " p " packets, " b " bytes, " q " streams given up"}'
! grep -l "failed" "$out"/log* > /dev/null
