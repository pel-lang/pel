#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel-prover -p pel
[ -n "$PEL_NOBUILD" ] || go build -o target/release/pel-check hol/check.go
module_jobs=${PEL_MODULE_JOBS:-8}
case "$module_jobs" in
  0*|*[!0-9]*) echo "PEL_MODULE_JOBS must be a positive integer" >&2; exit 1 ;;
esac
echo "modules: at most $module_jobs concurrent jobs"
here=$(pwd -P)
out=build/modules
mkdir -p $out
mkdir -p build/checkall
touch build/checkall/modules.start
t=prover/theories
python3 -I -B hol/mkdecode.py | cmp - $t/decoding.thy
python3 -I -B hol/mkexec.py $out/exec.gen.thy
cmp $out/exec.gen.thy $t/exec.thy
mkdir -p $out/encgen
python3 -I -B hol/mkenc.py $out/encgen
for f in enc enc_a enc_b enc_c; do cmp $out/encgen/$f.thy $t/$f.thy; done
m=examples/modules
pel=./target/release/pel
hidden=""
show=""

run() {
  rule='(version 1)(allow default)'
  for path in $hidden; do
    rule="$rule(deny file-read* (regex #\"^$here/$path\"))"
  done
  python3 -I hol/guard.py sandbox-exec -p "$rule" "$@"
}

prove() {
  name=$1; uses=$2; shift 2
  flags=""
  for lib in $uses; do
    if [ -f $out/${lib}_code.lib ]; then flags="$flags --use $out/${lib}_code.lib"; fi
    flags="$flags --use $out/$lib.lib"
  done
  libs=$(echo "$flags" | sed 's/--use//g')
  printf '%s\n' $libs > $out/$name.uses
  bin=./target/release/pel-prover
  [ -z "$PEL_KEEP" ] || bin=""
  key=$( { shasum -a 256 $bin "$@" $libs; echo "$PEL_LABEL_SECS $show"; } | shasum -a 256 | cut -d' ' -f1)
  if [ -z "$PEL_NOCACHE" ] && [ -f $out/$name.lib ] && [ -f $out/$name.holproof ] && [ "$(cat $out/$name.key 2>/dev/null)" = "$key" ]; then
    cat $out/$name.said
    echo "cached $name" >&2
    return 0
  fi
  rm -f $out/$name.key
  run ./target/release/pel-prover $flags --save $out/$name.lib "$@" \
    --export $out/$name.holproof $show > $out/$name.said || { cat $out/$name.said; return 1; }
  cat $out/$name.said
  echo $key > $out/$name.key
}

direct() {
  d_kind=$1; d_name=$2; d_uses=$3; d_face=$4; d_source=$5; shift 5
  d_show=$show
  show=""
  run $pel direct-code $d_kind $d_face $d_source $out/${d_name}_code.thy "$@"
  prove ${d_name}_code "$d_uses" $out/${d_name}_code.thy > $out/${d_name}_code.out
  run $pel direct-proof $d_kind $d_face $d_source $out/${d_name}_code.out $out/$d_name.thy "$@"
  show=$d_show
  if [ -f $out/${d_name}_shape.thy ]; then
    prove ${d_name}_shape "$d_uses sep layout" $out/${d_name}_shape.thy > $out/${d_name}_shape.out
    ( export PEL_LABEL_STEPS=${PEL_LABEL_STEPS:-${PEL_SEP_STEPS:-360000000}}; prove $d_name "$d_uses ${d_name}_code sep layout count ends conv meets2 links logic pieces reflect closing ${d_name}_shape" $out/$d_name.thy ) 2> $out/$d_name.err || { cat $out/$d_name.err; echo "PEL_OLD=0: $d_name: no proof on the new path ($(grep -v '^guard\|^cached' $out/$d_name.err | head -1 | cut -c1-300))"; return 1; }
  else
    prove $d_name "$d_uses ${d_name}_code" $out/$d_name.thy
  fi
}

check() {
  files=""
  for lib in $1; do
    if [ -f $out/${lib}_code.holproof ]; then files="$files $out/${lib}_code.holproof"; fi
    files="$files $out/$lib.holproof"
  done
  shift
  if [ -n "$PEL_PYCHECK" ]; then
    python3 -I hol/guard.py python3 -I hol/check.py $files "$@"
  else
    python3 -I hol/guard.py ./target/release/pel-check $files "$@"
  fi
}

n=0
pids=""
waiting=0
failed=0
collect_module() {
  set -- $pids
  entry=$1
  shift
  pids="$*"
  waiting=$((waiting - 1))
  wait "${entry%%:*}" || failed=1
  cat "$out/job${entry##*:}.log"
}
spawn() {
  if [ "$waiting" -ge "$module_jobs" ]; then collect_module; fi
  n=$((n+1))
  ( "$@" ) > $out/job$n.log 2>&1 &
  pids="$pids $!:$n"
  waiting=$((waiting + 1))
}
join() {
  while [ "$waiting" -gt 0 ]; do collect_module; done
  [ $failed = 0 ] || exit 1
}

machine="arm machine decoding link modular calls program sep layout trace count ends conv meets2 grow events"
compiler="function image direct links logic pieces reflect closing evtrace"
core="base arm machine decoding link modular calls program function image direct"
needs() {
  got=base
  for x in $machine $compiler; do
    [ $x = $1 ] && break
    case $1:$x in
      sep:*|trace:*|count:*|function:*|image:*|direct:*) case " $core " in *" $x "*) got="$got $x" ;; esac ;;
      events:*|evtrace:*) got="$got $x" ;;
      *:trace|*:grow|*:events) ;;
      *) got="$got $x" ;;
    esac
  done
  echo $got
}
prove base "" $t/bool.thy $t/num.thy $t/tree.thy $t/arith.thy $t/pel.thy $t/borrow.thy $t/seq.thy $t/specs.thy
show=hl_MULT_ASSOC
prove hl "base" $t/hl.thy
show=hl_alt_mult_assoc
prove hl_use "base hl" $t/hl_use.thy
show=bridge_add
prove hl_bridge "base" $t/hl_bridge.thy
show=""
sh hol/import.sh
for name in $machine $compiler; do
  case $name in
    trace) show=start_split_traces; prove trace "$(needs trace)" "$t/svc.thy" "$t/trace.thy" ;;
    evtrace) prove evtrace "$(needs evtrace)" "$t/place.thy" "$t/evtrace.thy" ;;
    *) prove "$name" "$(needs "$name")" "$t/$name.thy" ;;
  esac
  show=""
done
prove shape "$(needs meets2) meets2" $t/shape.thy
prove shape_tri "$(needs logic) logic shape" $t/shape_tri.thy
prove cells "$(needs logic) logic" prover/tests/cells.thy
for change in 's/sq_len s = 2/sq_len s = 1/' 's/sq_len s = 2 ==> //' 's/1 k) 0 = 1/1 k) 0 = 0/'; do
  sed "$change" prover/tests/cells.thy > "$out/invalid_cell.thy"
  if run ./target/release/pel-prover $(sed 's/^/--use /' "$out/cells.uses") "$out/invalid_cell.thy" \
      --export "$out/invalid_cell.trace" indirect_cell_bound > "$out/invalid_cell.log" 2>&1; then
    echo "accepted invalid cell equation" >&2
    exit 1
  fi
  grep -Eq 'indirect_cell_bound: (unsolved goal|line [0-9]+: simp: nothing to simplify)' "$out/invalid_cell.log" || {
    cat "$out/invalid_cell.log"
    exit 1
  }
done
model="$core"
two="sep layout count ends conv meets2 links grow"
prove echo1 "$model trace $two events" examples/echo1/echo1.thy
$pel interface $m/words.peli $out/words.thy
prove words "$model" $out/words.thy
model="$model words"

$pel interface $m/same.peli $out/same_face.thy
$pel interface $m/all_same.peli $out/all_same_face.thy $m/same.peli
$pel interface $m/common_len.peli $out/common_len_face.thy $m/same.peli $m/all_same.peli
prove same_face "$model" $out/same_face.thy
prove all_same_face "$model same_face" $out/all_same_face.thy
prove common_len_face "$model same_face all_same_face" $out/common_len_face.thy
$pel interface $m/common_prefix.peli $out/common_prefix_face.thy $m/same.peli
$pel interface $m/first_diff.peli $out/first_diff_face.thy $m/same.peli $m/common_prefix.peli
prove common_prefix_face "$model same_face" $out/common_prefix_face.thy
prove first_diff_face "$model same_face common_prefix_face" $out/first_diff_face.thy
$pel interface $m/put_u32.peli $out/put_face.thy $m/words.peli
$pel interface $m/write_pair.peli $out/pair_face.thy $m/words.peli $m/put_u32.peli
prove put_face "$model" $out/put_face.thy
prove pair_face "$model put_face" $out/pair_face.thy
$pel interface $m/get_u32.peli $out/get_face.thy $m/words.peli
$pel interface $m/skip_frames.peli $out/skip_face.thy $m/words.peli $m/get_u32.peli
prove get_face "$model" $out/get_face.thy
prove skip_face "$model get_face" $out/skip_face.thy
$pel interface $m/find_zero.peli $out/find_face.thy $m/words.peli $m/get_u32.peli
prove find_face "$model get_face" $out/find_face.thy
$pel interface $m/scan.peli $out/scan_face.thy $m/words.peli $m/get_u32.peli
prove scan_face "$model get_face" $out/scan_face.thy
$pel interface $m/round.peli $out/round_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove round_face "$model put_face get_face" $out/round_face.thy
$pel interface $m/local.peli $out/local_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove local_face "$model put_face get_face" $out/local_face.thy
$pel interface $m/stash.peli $out/stash_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove stash_face "$model put_face get_face" $out/stash_face.thy
$pel interface $m/bare.peli $out/bare_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove bare_face "$model put_face get_face" $out/bare_face.thy
$pel interface $m/twin.peli $out/twin_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove twin_face "$model put_face get_face" $out/twin_face.thy
$pel interface $m/rec.peli $out/rec_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove rec_face "$model put_face get_face" $out/rec_face.thy
$pel interface $m/poke.peli $out/poke_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove poke_face "$model put_face get_face" $out/poke_face.thy
$pel interface $m/mark.peli $out/mark_face.thy $m/words.peli $m/put_u32.peli
prove mark_face "$model put_face" $out/mark_face.thy
$pel interface $m/both.peli $out/both_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove both_face "$model put_face get_face" $out/both_face.thy
$pel interface $m/two.peli $out/two_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove two_face "$model put_face get_face" $out/two_face.thy
$pel interface $m/fill.peli $out/fill_face.thy $m/words.peli $m/put_u32.peli $m/get_u32.peli
prove fill_face "$model put_face get_face" $out/fill_face.thy
$pel interface $m/first_zero.peli $out/zero_face.thy $m/words.peli
prove zero_face "$model" $out/zero_face.thy
$pel interface $m/atq.peli $out/atq_face.thy $m/words.peli
prove atq_face "$model" $out/atq_face.thy
$pel interface $m/findq.peli $out/findq_face.thy $m/words.peli
prove findq_face "$model" $out/findq_face.thy
$pel interface $m/setq.peli $out/setq_face.thy $m/words.peli
prove setq_face "$model" $out/setq_face.thy
$pel interface $m/fillq.peli $out/fillq_face.thy $m/words.peli
prove fillq_face "$model" $out/fillq_face.thy
$pel interface $m/tableq.peli $out/tableq_face.thy $m/words.peli
prove tableq_face "$model" $out/tableq_face.thy
$pel interface $m/loopq.peli $out/loopq_face.thy $m/words.peli
prove loopq_face "$model" $out/loopq_face.thy
$pel interface $m/mixq.peli $out/mixq_face.thy $m/words.peli
prove mixq_face "$model" $out/mixq_face.thy
$pel interface $m/passq.peli $out/passq_face.thy $m/words.peli
prove passq_face "$model" $out/passq_face.thy
$pel interface $m/copyq.peli $out/copyq_face.thy $m/words.peli
prove copyq_face "$model" $out/copyq_face.thy
$pel interface $m/pokeq.peli $out/pokeq_face.thy $m/words.peli
prove pokeq_face "$model" $out/pokeq_face.thy
$pel interface $m/allq.peli $out/allq_face.thy $m/words.peli
prove allq_face "$model" $out/allq_face.thy
$pel interface $m/spill.peli $out/spill_face.thy $m/words.peli
prove spill_face "$model" $out/spill_face.thy
$pel interface $m/spillloop.peli $out/spillloop_face.thy $m/words.peli
prove spillloop_face "$model" $out/spillloop_face.thy
$pel interface $m/mixa.peli $out/mixa_face.thy $m/words.peli
prove mixa_face "$model" $out/mixa_face.thy
$pel interface $m/mixb.peli $out/mixb_face.thy $m/words.peli
prove mixb_face "$model" $out/mixb_face.thy
$pel interface $m/copy1q.peli $out/copy1q_face.thy $m/words.peli
prove copy1q_face "$model" $out/copy1q_face.thy
$pel interface $m/twoa.peli $out/twoa_face.thy $m/words.peli
prove twoa_face "$model" $out/twoa_face.thy
$pel interface $m/twob.peli $out/twob_face.thy $m/words.peli
prove twob_face "$model" $out/twob_face.thy
$pel interface $m/twoc.peli $out/twoc_face.thy $m/words.peli
prove twoc_face "$model" $out/twoc_face.thy
$pel interface $m/twod.peli $out/twod_face.thy $m/words.peli
prove twod_face "$model" $out/twod_face.thy
$pel interface $m/twoe.peli $out/twoe_face.thy $m/words.peli
prove twoe_face "$model" $out/twoe_face.thy
for x in bump peek usespan mkspan usemk firstn setn sumn usearr shade area usepix toggle count useflag clearn loopspan fillarr frame useframe tally applyop useop countadd weigh stepmsg usemsg sumto zeros wipe weight walkn peekat bumpat bump1 keepx; do
  $pel interface $m/$x.peli $out/${x}_face.thy $m/words.peli
  prove ${x}_face "$model" $out/${x}_face.thy
done
$pel interface $m/swapq.peli $out/swapq_face.thy $m/words.peli
prove swapq_face "$model" $out/swapq_face.thy
$pel interface $m/grid.peli $out/grid_face.thy $m/words.peli
prove grid_face "$model" $out/grid_face.thy
$pel interface $m/upper.peli $out/upper_face.thy
prove upper_face "$model" $out/upper_face.thy
$pel interface $m/shout.peli $out/shout_face.thy
prove shout_face "$model" $out/shout_face.thy
$pel interface $m/copy_word.peli $out/copy_face.thy $m/words.peli
prove copy_face "$model" $out/copy_face.thy
$pel interface lib/digits.peli $out/digits.thy
prove digits "$model" $out/digits.thy
$pel interface lib/decimal_width.peli $out/decimal_width.thy lib/digits.peli
prove decimal_width "$model digits" $out/decimal_width.thy
decimal="lib/digits.peli lib/decimal_width.peli"
for x in span_digits parse_dec put_dec; do
  $pel interface lib/$x.peli $out/${x}_face.thy $decimal
  prove ${x}_face "$model digits decimal_width" $out/${x}_face.thy
done
$pel interface examples/add/main.peli $out/add_face.thy $decimal
prove add_face "$model digits decimal_width" $out/add_face.thy

hidden="examples/bytes $t/neon $t/fast $out/same_a $out/neon $out/fast $out/link[123] examples/prefix $out/prefix_a examples/put $out/put_a $out/link4 examples/wire $out/get_a $out/link5 examples/upper $out/upper_a $out/link6 $out/upper_io examples/shout $out/shout_a $out/link7 $out/link8"
show=pel_all_same_contract
spawn direct caller all_same_b "$model same_face all_same_face" $m/all_same.peli $m/all_same.pel $m/same.peli

hidden="$hidden $m/all_same.pel$ $out/all_same_b"
show=pel_common_len_contract
spawn direct caller common_len_c "$model same_face all_same_face common_len_face" $m/common_len.peli $m/common_len.pel $m/all_same.peli

hidden="$hidden $m/common_len.pel$ $out/common_len_c"
show=pel_first_diff_contract
spawn direct caller first_diff_b "$model same_face common_prefix_face first_diff_face" $m/first_diff.peli $m/first_diff.pel $m/same.peli $m/common_prefix.peli

hidden="$hidden $m/first_diff.pel$ $out/first_diff_b"
show=pel_write_pair_contract
spawn direct caller pair_b "$model put_face pair_face" $m/write_pair.peli $m/write_pair.pel $m/put_u32.peli

hidden="$hidden $m/write_pair.pel$ $out/pair_b"
show=pel_skip_frames_contract
spawn direct caller skip_b "$model get_face skip_face" $m/skip_frames.peli $m/skip_frames.pel $m/get_u32.peli

show=pel_find_zero_contract
spawn direct caller find_b "$model get_face find_face" $m/find_zero.peli $m/find_zero.pel $m/get_u32.peli

show=pel_scan_contract
spawn direct caller scan_b "$model get_face scan_face" $m/scan.peli $m/scan.pel $m/get_u32.peli
show=pel_round_contract
spawn direct caller round_b "$model put_face get_face round_face" $m/round.peli $m/round.pel $m/put_u32.peli $m/get_u32.peli
show=pel_local_contract
spawn direct caller local_b "$model put_face get_face local_face" $m/local.peli $m/local.pel $m/put_u32.peli $m/get_u32.peli
show=pel_stash_contract
spawn direct caller stash_b "$model put_face get_face stash_face" $m/stash.peli $m/stash.pel $m/put_u32.peli $m/get_u32.peli
show=pel_bare_contract
spawn direct caller bare_b "$model put_face get_face bare_face" $m/bare.peli $m/bare.pel $m/put_u32.peli $m/get_u32.peli
show=pel_twin_contract
spawn direct caller twin_b "$model put_face get_face twin_face" $m/twin.peli $m/twin.pel $m/put_u32.peli $m/get_u32.peli
show=pel_rec_contract
spawn direct caller rec_b "$model put_face get_face rec_face" $m/rec.peli $m/rec.pel $m/put_u32.peli $m/get_u32.peli
show=pel_poke_contract
spawn direct caller poke_b "$model put_face get_face poke_face" $m/poke.peli $m/poke.pel $m/put_u32.peli $m/get_u32.peli
show=pel_mark_contract
spawn direct caller mark_b "$model put_face mark_face" $m/mark.peli $m/mark.pel $m/put_u32.peli
show=pel_both_contract
spawn direct caller both_b "$model put_face get_face both_face" $m/both.peli $m/both.pel $m/put_u32.peli $m/get_u32.peli
show=pel_two_contract
spawn direct caller two_b "$model put_face get_face two_face" $m/two.peli $m/two.pel $m/put_u32.peli $m/get_u32.peli
show=pel_fill_contract
spawn direct caller fill_b "$model put_face get_face fill_face" $m/fill.peli $m/fill.pel $m/put_u32.peli $m/get_u32.peli
show=pel_tableq_contract
spawn direct caller tableq_b "$model fillq_face atq_face tableq_face" $m/tableq.peli $m/tableq.pel $m/fillq.peli $m/atq.peli
show=pel_loopq_contract
spawn direct caller loopq_b "$model fillq_face atq_face loopq_face" $m/loopq.peli $m/loopq.pel $m/fillq.peli $m/atq.peli
show=pel_mixq_contract
spawn direct caller mixq_b "$model fillq_face atq_face mixq_face" $m/mixq.peli $m/mixq.pel $m/fillq.peli $m/atq.peli
show=pel_passq_contract
spawn direct caller passq_b "$model fillq_face atq_face setq_face passq_face" $m/passq.peli $m/passq.pel $m/fillq.peli $m/atq.peli $m/setq.peli
show=pel_copyq_contract
spawn direct caller copyq_b "$model fillq_face atq_face setq_face copyq_face" $m/copyq.peli $m/copyq.pel $m/fillq.peli $m/atq.peli $m/setq.peli
show=pel_pokeq_contract
spawn direct caller pokeq_b "$model fillq_face atq_face setq_face pokeq_face" $m/pokeq.peli $m/pokeq.pel $m/fillq.peli $m/atq.peli $m/setq.peli
show=pel_allq_contract
spawn direct caller allq_b "$model fillq_face atq_face setq_face allq_face" $m/allq.peli $m/allq.pel $m/fillq.peli $m/atq.peli $m/setq.peli
show=pel_spill_contract
spawn direct caller spill_b "$model atq_face spill_face" $m/spill.peli $m/spill.pel $m/atq.peli
show=pel_spillloop_contract
spawn direct caller spillloop_b "$model atq_face spillloop_face" $m/spillloop.peli $m/spillloop.pel $m/atq.peli
show=pel_twoa_contract
spawn direct caller twoa_b "$model atq_face twoa_face" $m/twoa.peli $m/twoa.pel $m/atq.peli
show=pel_twob_contract
spawn direct caller twob_b "$model atq_face twob_face" $m/twob.peli $m/twob.pel $m/atq.peli
show=pel_twoc_contract
spawn direct caller twoc_b "$model atq_face setq_face twoc_face" $m/twoc.peli $m/twoc.pel $m/atq.peli $m/setq.peli
show=pel_twod_contract
spawn direct caller twod_b "$model atq_face copy1q_face twod_face" $m/twod.peli $m/twod.pel $m/atq.peli $m/copy1q.peli
show=pel_twoe_contract
spawn direct caller twoe_b "$model atq_face copy1q_face twoe_face" $m/twoe.peli $m/twoe.pel $m/atq.peli $m/copy1q.peli
show=pel_usespan_contract
spawn direct caller usespan_b "$model bump_face peek_face usespan_face" $m/usespan.peli $m/usespan.pel $m/bump.peli $m/peek.peli
show=pel_usemk_contract
spawn direct caller usemk_b "$model mkspan_face peek_face usemk_face" $m/usemk.peli $m/usemk.pel $m/mkspan.peli $m/peek.peli
show=pel_usearr_contract
spawn direct caller usearr_b "$model setn_face firstn_face usearr_face" $m/usearr.peli $m/usearr.pel $m/setn.peli $m/firstn.peli
show=pel_usepix_contract
spawn direct caller usepix_b "$model shade_face area_face usepix_face" $m/usepix.peli $m/usepix.pel $m/shade.peli $m/area.peli
show=pel_useflag_contract
spawn direct caller useflag_b "$model toggle_face count_face useflag_face" $m/useflag.peli $m/useflag.pel $m/toggle.peli $m/count.peli
show=pel_loopspan_contract
spawn direct caller loopspan_b "$model bump_face loopspan_face" $m/loopspan.peli $m/loopspan.pel $m/bump.peli
show=pel_fillarr_contract
spawn direct caller fillarr_b "$model setn_face fillarr_face" $m/fillarr.peli $m/fillarr.pel $m/setn.peli
show=pel_useframe_contract
spawn direct caller useframe_b "$model frame_face useframe_face" $m/useframe.peli $m/useframe.pel $m/frame.peli
show=pel_useop_contract
spawn direct caller useop_b "$model applyop_face useop_face" $m/useop.peli $m/useop.pel $m/applyop.peli
show=pel_usemsg_contract
spawn direct caller usemsg_b "$model stepmsg_face usemsg_face" $m/usemsg.peli $m/usemsg.pel $m/stepmsg.peli
for x in sumto zeros wipe; do
  show=pel_${x}_whole
  spawn direct caller ${x}_b "$model ${x}_face" $m/$x.peli $m/$x.pel $m/$x.peli
done
show=pel_peekat_contract
spawn direct caller peekat_b "$model peek_face peekat_face" $m/peekat.peli $m/peekat.pel $m/peek.peli
show=pel_bumpat_contract
spawn direct caller bumpat_b "$model bump_face bumpat_face" $m/bumpat.peli $m/bumpat.pel $m/bump.peli
show=pel_keepx_contract
spawn direct caller keepx_b "$model bump1_face keepx_face" $m/keepx.peli $m/keepx.pel $m/bump1.peli
show=pel_walkn_whole
spawn direct caller walkn_b "$model weight_face walkn_face" $m/walkn.peli $m/walkn.pel $m/weight.peli $m/walkn.peli
show=pel_tally_contract
spawn direct caller tally_b "$model tally_face" $m/tally.peli $m/tally.pel

hidden="$hidden $m/skip_frames.pel$ $out/skip_b"
show=pel_copy_word_contract
spawn direct caller copy_b "$model get_face put_face copy_face" $m/copy_word.peli $m/copy_word.pel $m/get_u32.peli $m/put_u32.peli

hidden="$hidden $m/copy_word.pel$ $out/copy_b lib/span_digits.pel$ lib/parse_dec.pel$ lib/put_dec.pel$ $out/span_digits_a $out/parse_dec_a $out/put_dec_a $out/link9"
show=pel_main_contract
spawn direct caller add_b "$model digits decimal_width span_digits_face parse_dec_face put_dec_face add_face" examples/add/main.peli examples/add/main.pel $decimal lib/span_digits.peli lib/parse_dec.peli lib/put_dec.peli
hidden=""
show=""

spawn direct leaf same_a1 "$model same_face" $m/same.peli examples/bytes.pel
spawn direct leaf prefix_a "$model same_face common_prefix_face" $m/common_prefix.peli examples/prefix.pel
spawn direct leaf put_a "$model put_face" $m/put_u32.peli examples/put.pel
spawn direct leaf get_a "$model get_face" $m/get_u32.peli examples/wire.pel
spawn direct leaf upper_a "$model upper_face" $m/upper.peli examples/upper.pel
spawn direct leaf shout_a "$model shout_face" $m/shout.peli examples/shout.pel
spawn direct leaf zero_a "$model zero_face" $m/first_zero.peli $m/first_zero.pel
spawn direct leaf atq_a "$model atq_face" $m/atq.peli $m/atq.pel
spawn direct leaf findq_a "$model findq_face" $m/findq.peli $m/findq.pel
spawn direct leaf setq_a "$model setq_face" $m/setq.peli $m/setq.pel
spawn direct leaf fillq_a "$model fillq_face" $m/fillq.peli $m/fillq.pel
spawn direct leaf swapq_a "$model swapq_face" $m/swapq.peli $m/swapq.pel
spawn direct leaf mixa_a "$model mixa_face" $m/mixa.peli $m/mixa.pel
spawn direct leaf mixb_a "$model mixb_face" $m/mixb.peli $m/mixb.pel
spawn direct leaf copy1q_a "$model copy1q_face" $m/copy1q.peli $m/copy1q.pel
spawn direct leaf bump_a "$model bump_face" $m/bump.peli $m/bump.pel
spawn direct leaf peek_a "$model peek_face" $m/peek.peli $m/peek.pel
spawn direct leaf mkspan_a "$model mkspan_face" $m/mkspan.peli $m/mkspan.pel
for x in firstn setn sumn shade area toggle count clearn frame applyop countadd weigh stepmsg weight bump1; do
  spawn direct leaf ${x}_a "$model ${x}_face" $m/$x.peli $m/$x.pel
done
spawn direct leaf grid_a "$model grid_face" $m/grid.peli $m/grid.pel
for x in span_digits parse_dec put_dec; do
  spawn direct leaf ${x}_a "$model digits decimal_width ${x}_face" lib/$x.peli lib/$x.pel $decimal
done
neon_chain() {
  prove neon "base arm machine" $t/minv.thy $t/neon.thy
  prove fast "base arm machine decoding neon" $t/fast.thy
  prove same_a2 "$model same_face neon fast" $t/fast_same.thy
  prove x86 "base arm machine" $t/x86.thy
  prove x86examples "$model x86" $t/x86examples.thy
}
spawn neon_chain
enc_chain() {
  show=qrun_go
  prove exec "base arm machine" $t/exec.thy
  show=""
  prove exec_cases "base arm machine exec" $t/exec_cases.thy
  prove enc_a "base arm machine decoding" $t/enc_a.thy
  prove enc_b "base arm machine decoding" $t/enc_b.thy
  prove enc_c "base arm machine decoding" $t/enc_c.thy
  show=trip_ext
  prove enc "base arm machine decoding enc_a enc_b enc_c" $t/enc.thy
  show=""
  check "base arm machine decoding enc_a enc_b enc_c enc exec exec_cases"
}
spawn enc_chain
join
echo "checking B without any A, then C without B"
spawn check "$model same_face all_same_face all_same_b"
spawn check "$model trace"
spawn check "base $machine"
spawn check "$model same_face all_same_face common_len_face common_len_c"
join
shasum -a 256 $out/all_same_b.* $out/common_len_c.* > $out/fixed.sha256

users="same_face all_same_face common_len_face all_same_b common_len_c"
top="pel_common_len:common_len pel_all_same:all_same"
$pel link $m/common_len.peli $out/link1.thy one $top pel_same:same
$pel link $m/common_len.peli $out/link2.thy two $top fast:same
meaning="$(cat hol/model.names) spec_equal_def pel_common_len_requires_def pel_common_len_ensures_def"
show="$meaning one_machine_def one_size_def one_machine_code"
spawn prove link1 "$model $two $users same_a1" $out/link1.thy
show="$meaning two_machine_def two_size_def two_machine_code"
spawn prove link2 "$model $two $users neon fast same_a2" $out/link2.thy
$pel link $m/first_diff.peli $out/link3.thy three 'pel_first_diff:first_diff(pel_same:same,pel_common_prefix:common_prefix)'
tree="same_face common_prefix_face first_diff_face first_diff_b same_a1 prefix_a"
show="$(cat hol/model.names) spec_equal_def spec_matches_def pel_first_diff_requires_def pel_first_diff_ensures_def three_machine_def three_size_def three_machine_code"
spawn prove link3 "$model $two $tree" $out/link3.thy
$pel link $m/write_pair.peli $out/link4.thy four 'pel_write_pair:write_pair(pel_put_u32:put_u32)'
writer="put_face pair_face pair_b put_a"
show="$(cat hol/model.names) spec_be32_def pel_write_pair_requires_def pel_write_pair_ensures_def four_machine_def four_size_def four_machine_code"
spawn prove link4 "$model $two $writer" $out/link4.thy
$pel link $m/skip_frames.peli $out/link5.thy five 'pel_skip_frames:skip_frames(pel_get_u32:get_u32)'
looper="get_face skip_face skip_b get_a"
show="$(cat hol/model.names) pel_skip_frames_requires_def pel_skip_frames_ensures_def five_machine_def five_size_def five_machine_code"
spawn prove link5 "$model $two $looper" $out/link5.thy
$pel link $m/upper.peli $out/link6.thy six 'pel_upper:upper'
upper_chain() {
  show="$(cat hol/model.names) spec_lower_def pel_upper_requires_def pel_upper_ensures_def six_machine_def six_size_def six_machine_code"
  prove link6 "$model $two upper_face upper_a" $out/link6.thy
  show="read_done_def written_def upper_io"
  prove upper_io "$model $two upper_face upper_a link6" examples/upper_io.thy
}
spawn upper_chain
$pel link $m/shout.peli $out/link7.thy seven 'pel_shout:shout'
show="$(cat hol/model.names) spec_lower_def pel_shout_requires_def pel_shout_ensures_def seven_machine_def seven_size_def seven_machine_code"
spawn prove link7 "$model $two shout_face shout_a" $out/link7.thy
$pel link $m/copy_word.peli $out/link8.thy eight 'pel_copy_word:copy_word(pel_get_u32:get_u32,pel_put_u32:put_u32)'
copier="get_face put_face copy_face copy_b get_a put_a"
show="$(cat hol/model.names) spec_be32_def pel_copy_word_requires_def pel_copy_word_ensures_def eight_machine_def eight_size_def eight_machine_code"
spawn prove link8 "$model $two $copier" $out/link8.thy
$pel link examples/add/main.peli $out/link9.thy add 'pel_main:main(pel_span_digits:span_digits,pel_parse_dec:parse_dec,pel_put_dec:put_dec)'
adder="digits decimal_width span_digits_face parse_dec_face put_dec_face add_face add_b span_digits_a parse_dec_a put_dec_a"
show="$(cat hol/model.names) spec_digit_def spec_dec_def spec_dec_raw_def spec_tens_def spec_tens_raw_def spec_run_def spec_shows_def pel_main_requires_def pel_main_ensures_def add_machine_def add_size_def add_machine_code"
spawn prove link9 "$model $two $adder" $out/link9.thy
join
shasum -a 256 -c $out/fixed.sha256

echo "checking each whole program"
spawn check "$model $two $users same_a1 link1" one_machine $out/one.bin
spawn check "$model $two $users neon fast same_a2 link2" two_machine $out/two.bin
spawn check "$model $two $tree link3" three_machine $out/three.bin
spawn check "$model $two $writer link4" four_machine $out/four.bin
spawn check "$model $two $looper link5" five_machine $out/five.bin
spawn check "$model $two upper_face upper_a link6 upper_io" six_machine $out/six.bin
spawn check "$model $two shout_face shout_a link7" seven_machine $out/seven.bin
spawn check "$model $two $copier link8" eight_machine $out/eight.bin
spawn check "$model $two $adder link9" add_machine $out/add.bin
join
$pel exe $out/six.bin $out/upper
$pel exe $out/seven.bin $out/shout split
$pel exe $out/add.bin $out/add split
python3 -I hol/test_check.py
PEL_CHECKER=./target/release/pel-check python3 -I hol/test_check.py
python3 -I hol/checkall.py --go ./target/release/pel-check --py "$(echo base $machine $compiler cells | tr ' ' ',')" --since build/checkall/modules.start --log build/checkall/modules $out
