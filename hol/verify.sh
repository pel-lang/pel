#!/bin/sh
set -e
cd "$(dirname "$0")/.."
[ -n "$PEL_NOBUILD" ] || cargo build -q --release -p pel-prover -p pel
mkdir -p build
export PEL_CHECK_READS=1
go test hol/check.go hol/check_test.go
go test hol/check.go hol/policy.go hol/abi.go hol/records.go hol/delivery.go hol/library.go hol/artifact.go hol/owner_test.go hol/records_test.go hol/command_test.go
python3 -I -B hol/test_devloop.py
python3 -I -B hol/test_runbench.py
python3 -I -B hol/test_upgrade.py
python3 -I -B hol/test_revalidate.py
python3 -I -B hol/test_rebuild.py
python3 -I -B hol/test_receiver.py
python3 -I -B hol/test_candidate.py
python3 -I -B hol/test_boundary.py
python3 -I -B hol/test_ledger.py
python3 -I -B hol/test_sampling.py
python3 -I -B hol/test_editloop.py
python3 -I -B hol/test_edit_defaults.py
python3 -I -B hol/test_edit_overlap.py
python3 -I -B hol/test_replay_compare.py
python3 -I -B hol/test_loopmix.py
python3 -I -B hol/test_frames.py
python3 -I -B hol/test_diagnostics.py
python3 -I -B hol/test_library.py
python3 -I -B hol/test_linux.py
python3 -I -B hol/test_resize.py
python3 -I -B hol/test_ownership.py
python3 -I -B hol/test_fields.py
python3 -I -B hol/test_arenas.py
python3 -I -B hol/test_vectors.py
python3 -I -B hol/test_modules.py
python3 -I -B hol/test_units.py
python3 -I -B hol/test_windows.py
python3 -I -B hol/test_nested.py
python3 -I -B hol/test_variants.py
python3 -I -B hol/test_lean.py
python3 -I -B hol/test_guidance.py
python3 -I -B hol/test_spans.py
python3 -I -B hol/test_mutable.py
python3 -I -B hol/test_lanes.py
python3 -I -B hol/test_install.py
python3 -I -B hol/test_returns.py
python3 -I -B hol/test_slots.py
python3 -I -B hol/test_remap.py
python3 -I -B hol/test_conversions.py
python3 -I -B hol/test_samples.py
python3 -I -B hol/test_decisions.py
python3 -I -B hol/test_recursive_edits.py
python3 -I -B hol/test_forwarding.py
python3 -I -B hol/test_transfers.py
python3 -I -B hol/test_access.py
python3 -I -B hol/test_queue.py
python3 -I -B hol/test_scope.py
python3 -I -B hol/test_systems_runtime.py
python3 -I -B hol/test_bloblib.py
python3 -I -B hol/test_collections.py
python3 -I -B hol/test_cursors.py
python3 -I -B hol/test_dispatch.py
python3 -I -B hol/test_distribution.py
python3 -I -B hol/test_equations.py
python3 -I -B hol/test_extents.py
python3 -I -B hol/test_fieldviews.py
python3 -I -B hol/test_fifo.py
python3 -I -B hol/test_grouped.py
python3 -I -B hol/test_guards.py
python3 -I -B hol/test_guided_runtime.py
python3 -I -B hol/test_gvec.py
python3 -I -B hol/test_heap.py
python3 -I -B hol/test_mapped.py
python3 -I -B hol/test_motion.py
python3 -I -B hol/test_outcomes.py
python3 -I -B hol/test_ownedslots.py
python3 -I -B hol/test_placement.py
python3 -I -B hol/test_propagate.py
python3 -I -B hol/test_results.py
python3 -I -B hol/test_stackargs.py
python3 -I -B hol/test_stackgate.py
python3 -I -B hol/test_pair.py
python3 -I -B hol/test_rangelib.py
python3 -I -B hol/test_lendlib.py
python3 -I -B hol/test_limit.py
python3 -I -B hol/test_tableview.py
python3 -I -B hol/test_trycollect.py
python3 -I -B hol/test_utext.py
python3 -I -B hol/test_views.py
python3 -I -B hol/test_windowsafe.py
python3 -I -B hol/test_wordvalues.py
python3 -I -B hol/test_roundtrip_command.py
python3 -I -B hol/test_commands.py
python3 -I -B hol/test_worker_memory.py

modules_and_cpu() {
  sh hol/modules.sh > build/modules.log 2>&1 || { cat build/modules.log; exit 1; }
  cat build/modules.log
  for name in one two; do
    ./target/release/pel-cpu run pel_common_len build/modules/$name.bin
  done
  ./target/release/pel-cpu sample 20 build/cpu.thy
  mlib="--use build/modules/base.lib --use build/modules/arm.lib --use build/modules/machine.lib --use build/modules/decoding.lib"
  pieces=$(python3 -I hol/pieces.py build/cpu.thy 40)
  [ -n "$pieces" ]
  for piece in $pieces; do
    python3 -I hol/guard.py ./target/release/pel-prover $mlib "$piece" --export "${piece%.thy}.holproof"
  done
}

if [ "${PEL_OVERLAP_PROOFS:-}" = 1 ] && [ -n "$PEL_NOBUILD" ]; then
  modules_and_cpu &
  modules=$!
  sh hol/projects.sh "$@" > build/verify-projects.log 2>&1 &
  projects=$!
  failed=0
  wait "$modules" || failed=1
  wait "$projects" || failed=1
  cat build/verify-projects.log
  exit "$failed"
fi
modules_and_cpu
PEL_MODEL="$(pwd)/build/modules" sh hol/projects.sh "$@"
