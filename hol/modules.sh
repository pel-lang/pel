#!/bin/sh
set -e
cd "$(dirname "$0")/.."
cargo build -q --release -p pel-prover -p pel
here=$(pwd -P)
out=build/modules
mkdir -p $out
t=prover/theories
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
  run ./target/release/pel-prover $flags --save $out/$name.lib "$@" \
    --export $out/$name.holproof $show
}

direct() {
  d_kind=$1; d_name=$2; d_uses=$3; d_face=$4; d_source=$5; shift 5
  d_show=$show
  show=""
  rm -f $out/${d_name}_code.lib
  run $pel direct-code $d_kind $d_face $d_source $out/${d_name}_code.thy "$@"
  prove ${d_name}_code "$d_uses" $out/${d_name}_code.thy > $out/${d_name}_code.out
  run $pel direct-proof $d_kind $d_face $d_source $out/${d_name}_code.out $out/$d_name.thy "$@"
  show=$d_show
  prove $d_name "$d_uses ${d_name}_code" $out/$d_name.thy
}

check() {
  files=""
  for lib in $1; do
    if [ -f $out/${lib}_code.holproof ]; then files="$files $out/${lib}_code.holproof"; fi
    files="$files $out/$lib.holproof"
  done
  shift
  python3 -I hol/guard.py python3 -I hol/check.py $files "$@"
}

n=0
pids=""
spawn() {
  n=$((n+1))
  ( "$@" ) > $out/job$n.log 2>&1 &
  pids="$pids $!:$n"
}
join() {
  failed=0
  for pn in $pids; do
    wait ${pn%%:*} || failed=1
    cat $out/job${pn##*:}.log
  done
  pids=""
  [ $failed = 0 ] || exit 1
}

prove base "" $t/bool.thy $t/num.thy $t/tree.thy $t/arith.thy $t/pel.thy $t/borrow.thy
model=base
for name in arm machine decoding link modular calls program function image direct; do
  prove $name "$model" $t/$name.thy
  model="$model $name"
done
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
$pel interface $m/first_zero.peli $out/zero_face.thy $m/words.peli
prove zero_face "$model" $out/zero_face.thy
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
for x in span_digits parse_dec put_dec; do
  $pel interface lib/$x.peli $out/${x}_face.thy lib/digits.peli
  prove ${x}_face "$model digits" $out/${x}_face.thy
done
$pel interface examples/add/main.peli $out/add_face.thy lib/digits.peli
prove add_face "$model digits" $out/add_face.thy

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

hidden="$hidden $m/skip_frames.pel$ $out/skip_b"
show=pel_copy_word_contract
spawn direct caller copy_b "$model get_face put_face copy_face" $m/copy_word.peli $m/copy_word.pel $m/get_u32.peli $m/put_u32.peli

hidden="$hidden $m/copy_word.pel$ $out/copy_b lib/span_digits.pel$ lib/parse_dec.pel$ lib/put_dec.pel$ $out/span_digits_a $out/parse_dec_a $out/put_dec_a $out/link9"
show=pel_main_contract
spawn direct caller add_b "$model digits span_digits_face parse_dec_face put_dec_face add_face" examples/add/main.peli examples/add/main.pel lib/digits.peli lib/span_digits.peli lib/parse_dec.peli lib/put_dec.peli
hidden=""
show=""

spawn direct leaf same_a1 "$model same_face" $m/same.peli examples/bytes.pel
spawn direct leaf prefix_a "$model same_face common_prefix_face" $m/common_prefix.peli examples/prefix.pel
spawn direct leaf put_a "$model put_face" $m/put_u32.peli examples/put.pel
spawn direct leaf get_a "$model get_face" $m/get_u32.peli examples/wire.pel
spawn direct leaf upper_a "$model upper_face" $m/upper.peli examples/upper.pel
spawn direct leaf shout_a "$model shout_face" $m/shout.peli examples/shout.pel
spawn direct leaf zero_a "$model zero_face" $m/first_zero.peli $m/first_zero.pel
spawn direct leaf grid_a "$model grid_face" $m/grid.peli $m/grid.pel
for x in span_digits parse_dec put_dec; do
  spawn direct leaf ${x}_a "$model digits ${x}_face" lib/$x.peli lib/$x.pel lib/digits.peli
done
neon_chain() {
  prove neon "base arm machine" $t/neon.thy
  prove fast "base arm machine decoding neon" $t/fast.thy
  prove same_a2 "$model same_face neon fast" $t/fast_same.thy
}
spawn neon_chain
join
echo "checking B without any A, then C without B"
spawn check "$model same_face all_same_face all_same_b"
spawn check "$model same_face all_same_face common_len_face common_len_c"
join
shasum -a 256 $out/all_same_b.* $out/common_len_c.* > $out/fixed.sha256

users="same_face all_same_face common_len_face all_same_b common_len_c"
top="pel_common_len:common_len pel_all_same:all_same"
$pel link $m/common_len.peli $out/link1.thy one $top pel_same:same
$pel link $m/common_len.peli $out/link2.thy two $top fast:same
meaning="$(cat hol/model.names) spec_equal_def pel_common_len_requires_def pel_common_len_ensures_def"
show="$meaning one_machine_def one_size_def one_machine_code"
spawn prove link1 "$model $users same_a1" $out/link1.thy
show="$meaning two_machine_def two_size_def two_machine_code"
spawn prove link2 "$model $users neon fast same_a2" $out/link2.thy
$pel link $m/first_diff.peli $out/link3.thy three 'pel_first_diff:first_diff(pel_same:same,pel_common_prefix:common_prefix)'
tree="same_face common_prefix_face first_diff_face first_diff_b same_a1 prefix_a"
show="$(cat hol/model.names) spec_equal_def spec_matches_def pel_first_diff_requires_def pel_first_diff_ensures_def three_machine_def three_size_def three_machine_code"
spawn prove link3 "$model $tree" $out/link3.thy
$pel link $m/write_pair.peli $out/link4.thy four 'pel_write_pair:write_pair(pel_put_u32:put_u32)'
writer="put_face pair_face pair_b put_a"
show="$(cat hol/model.names) spec_be32_def pel_write_pair_requires_def pel_write_pair_ensures_def four_machine_def four_size_def four_machine_code"
spawn prove link4 "$model $writer" $out/link4.thy
$pel link $m/skip_frames.peli $out/link5.thy five 'pel_skip_frames:skip_frames(pel_get_u32:get_u32)'
looper="get_face skip_face skip_b get_a"
show="$(cat hol/model.names) pel_skip_frames_requires_def pel_skip_frames_ensures_def five_machine_def five_size_def five_machine_code"
spawn prove link5 "$model $looper" $out/link5.thy
$pel link $m/upper.peli $out/link6.thy six 'pel_upper:upper'
upper_chain() {
  show="$(cat hol/model.names) spec_lower_def pel_upper_requires_def pel_upper_ensures_def six_machine_def six_size_def six_machine_code"
  prove link6 "$model upper_face upper_a" $out/link6.thy
  show="read_done_def written_def upper_io"
  prove upper_io "$model upper_face upper_a link6" examples/upper_io.thy
}
spawn upper_chain
$pel link $m/shout.peli $out/link7.thy seven 'pel_shout:shout'
show="$(cat hol/model.names) spec_lower_def pel_shout_requires_def pel_shout_ensures_def seven_machine_def seven_size_def seven_machine_code"
spawn prove link7 "$model shout_face shout_a" $out/link7.thy
$pel link $m/copy_word.peli $out/link8.thy eight 'pel_copy_word:copy_word(pel_get_u32:get_u32,pel_put_u32:put_u32)'
copier="get_face put_face copy_face copy_b get_a put_a"
show="$(cat hol/model.names) spec_be32_def pel_copy_word_requires_def pel_copy_word_ensures_def eight_machine_def eight_size_def eight_machine_code"
spawn prove link8 "$model $copier" $out/link8.thy
$pel link examples/add/main.peli $out/link9.thy add 'pel_main:main(pel_span_digits:span_digits,pel_parse_dec:parse_dec,pel_put_dec:put_dec)'
adder="digits span_digits_face parse_dec_face put_dec_face add_face add_b span_digits_a parse_dec_a put_dec_a"
show="$(cat hol/model.names) spec_digit_def spec_dec_def spec_dec_raw_def spec_tens_def spec_tens_raw_def spec_run_def spec_shows_def pel_main_requires_def pel_main_ensures_def add_machine_def add_size_def add_machine_code"
spawn prove link9 "$model $adder" $out/link9.thy
join
shasum -a 256 -c $out/fixed.sha256

echo "checking each whole program"
spawn check "$model $users same_a1 link1" one_machine $out/one.bin
spawn check "$model $users neon fast same_a2 link2" two_machine $out/two.bin
spawn check "$model $tree link3" three_machine $out/three.bin
spawn check "$model $writer link4" four_machine $out/four.bin
spawn check "$model $looper link5" five_machine $out/five.bin
spawn check "$model upper_face upper_a link6 upper_io" six_machine $out/six.bin
spawn check "$model shout_face shout_a link7" seven_machine $out/seven.bin
spawn check "$model $copier link8" eight_machine $out/eight.bin
spawn check "$model $adder link9" add_machine $out/add.bin
join
$pel exe $out/six.bin $out/upper
$pel exe $out/seven.bin $out/shout split
$pel exe $out/add.bin $out/add split
