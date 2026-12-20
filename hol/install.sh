#!/bin/sh
set -eu
platform=host
if [ "${1:-}" = --linux-arm64 ]; then
  platform=linux-arm64
  shift
fi
if [ "$#" -ne 1 ] || [ -z "$1" ]; then
  echo "usage: sh hol/install.sh [--linux-arm64] NEW_DIRECTORY" >&2
  exit 1
fi
case "$1" in
  /*) dest=$1 ;;
  *) dest="$(pwd)/$1" ;;
esac
if [ -e "$dest" ] || [ -L "$dest" ]; then
  echo "installation needs a new directory at $dest" >&2
  exit 1
fi
cd "$(dirname "$0")/.."
if [ "$platform" = linux-arm64 ]; then
  sh hol/linux-tools.sh
  binaries=target/aarch64-unknown-linux-musl/release
  tools="pel pel-prover pel-check pel-verify"
else
  sh hol/tools.sh
  binaries=target/release
  tools="pel pel-prover pel-cpu pel-check pel-verify"
fi
parent=$(dirname "$dest")
mkdir -p "$parent"
stage=$(mktemp -d "$parent/.pel-install.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
share="$stage/share/pel"
mkdir -p "$stage/bin" "$share/hol" "$share/prover/theories" "$share/lib" "$share/docs"
for tool in $tools; do
  cp "$binaries/$tool" "$stage/bin/$tool"
done
if [ "$platform" = host ]; then
  mkdir -p "$share/linux-arm64"
  cp target/release/linux-arm64/pel-verify "$share/linux-arm64/"
fi
cp hol/check.py hol/checkall.py hol/build.py hol/ct.py hol/ctgiven.py hol/guard.py hol/roundtrip.py hol/library.py hol/application.py hol/units.py "$share/hol/"
cp hol/benchwork.py hol/devloop.py hol/proofbench.py hol/replaybench.py hol/measure.py hol/loopbudget.py hol/devloop.json hol/features.json hol/toolbench.json hol/toolbench-v1.json hol/scale.json hol/cachecheck.py "$share/hol/"
mkdir -p "$share/benchmarks/native" "$share/benchmarks/editloop" "$share/benchmarks/access"
cp benchmarks/access/*.c benchmarks/access/*.h benchmarks/access/*.rs benchmarks/access/*.py \
   benchmarks/access/*.json "$share/benchmarks/access/"
mkdir -p "$share/benchmarks/units"
cp benchmarks/units/*.py "$share/benchmarks/units/"
mkdir -p "$share/benchmarks/windows"
cp benchmarks/windows/*.py "$share/benchmarks/windows/"
mkdir -p "$share/benchmarks/ownership"
cp benchmarks/ownership/*.py benchmarks/ownership/*.c benchmarks/ownership/*.rs "$share/benchmarks/ownership/"
mkdir -p "$share/benchmarks/fields"
cp benchmarks/fields/*.py benchmarks/fields/*.c benchmarks/fields/*.h benchmarks/fields/*.rs benchmarks/fields/*.policy "$share/benchmarks/fields/"
cp benchmarks/editloop/*.py "$share/benchmarks/editloop/"
cp hol/editcheck.py hol/editbudget.py hol/edit.json "$share/hol/"
cp benchmarks/native/*.c benchmarks/native/*.h benchmarks/native/*.rs benchmarks/native/*.py \
   benchmarks/native/*.policy benchmarks/native/*.pel "$share/benchmarks/native/"
cp hol/runbench.py hol/runcontrol.py hol/runbudget.py hol/runreport.py hol/runpair.py hol/runreport.html hol/runbench.json "$share/hol/"
mkdir -p "$share/hol/clients" "$share/hol/linux"
cp hol/systems.py hol/language.py hol/regions.py hol/calls.py hol/atomics.py hol/codegen.py hol/loopcheck.py hol/bulkcheck.py hol/homescheck.py hol/handoffcheck.py hol/fieldcheck.py hol/arenacheck.py hol/veccheck.py hol/modulecheck.py hol/unitcheck.py hol/readcheck.py hol/nestedcheck.py hol/variantcheck.py hol/leancheck.py hol/guidancecheck.py hol/windowcheck.py hol/mutablecheck.py hol/lanecheck.py hol/returncheck.py hol/slotcheck.py hol/mapcheck.py hol/conversioncheck.py hol/samplecheck.py hol/decisioncheck.py hol/forwardcheck.py hol/transfercheck.py hol/groupcheck.py hol/equationcheck.py hol/handoff_bad.sh hol/linux.py hol/native.py "$share/hol/"
cp hol/clients/*.c hol/clients/*.rs hol/clients/*.s hol/clients/*.h hol/clients/*.thy hol/clients/*.policy "$share/hol/clients/"
cp hol/linux/boot.swift hol/linux/init.go "$share/hol/linux/"
cp prover/theories/obs.thy prover/theories/obsgiven.thy prover/theories/lsehistory.thy "$share/prover/theories/"
cp lib/*.pel lib/*.peli lib/*.steps lib/*.thy lib/*.h "$share/lib/"
cp LICENSE "$share/"
cp docs/*.md "$share/docs/"
for tree in experiments/ga-trial experiments/ga-revisions experiments/ga-measurements experiments/devloop; do
  for file in "$tree"/*.json "$tree"/*.lock "$tree"/*.py "$tree"/*/main.pel "$tree"/*/main.peli; do
    if [ -f "$file" ]; then
      mkdir -p "$share/$(dirname "$file")"
      cp "$file" "$share/$file"
    fi
  done
done
for name in first mask trim reverse records generic \
            checker hilbert upcase count kvwire filekv readframe readstats readpair readtally regiontouch regionfill regioncopy regionarena atomicfifo atomicrefs firsttab copy exact_copy wordcopy given_signed given_ext chacha20 byteslib wordlib portlib netword signedlib scanlib probes remap conversions samples decisions bufferlib wordbuf slicelib pairbuf packetlib scratch owned recordlib calllib branchlib integerlib looplib composelib packedlib storeslib rangeslib bytefill rangebuf resizelib vectorlib sequencelib reservelib batchlib siblinglib withinlib handoff handoff_bad owner_fields arenas vec vectors vecuse windows nested variants guidance returns returns_alt slots rows entries partread partview cutproof units units/entry units/public units/sequence stackread ringread elements searchlib editlib deltaencode deltadecode delta scanwire slotpool orderedmap hashmap mapapi stream ledgercli ledgerservice journal kv mailbox mailrelay; do
  mkdir -p "$share/examples/$name"
  for source in "examples/$name"/*.pel "examples/$name"/*.peli "examples/$name"/*.hints "examples/$name"/*.steps \
                "examples/$name"/*.code "examples/$name"/*.proof "examples/$name"/*.lemmas "examples/$name"/pel.toml \
                "examples/$name"/pel.lib.json "examples/$name"/*.law "examples/$name"/*.thy "examples/$name"/pel.pkg.json \
                "examples/$name"/pel.app.json "examples/$name"/entry.c; do
    if [ -f "$source" ]; then cp "$source" "$share/examples/$name/"; fi
  done
done
cp examples/README.md "$share/examples/"
cp examples/handoff_bad/expected.tsv examples/handoff_bad/x86.toml "$share/examples/handoff_bad/"
(
  cd "$stage"
  find bin share -type f | LC_ALL=C sort | xargs shasum -a 256 > SHA256SUMS
  shasum -a 256 -c SHA256SUMS > /dev/null
)
mv "$stage" "$dest"
trap - EXIT
printf 'Installed %s\n' "$dest"
