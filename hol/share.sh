set -eu
share=$1
mkdir -p "$share/hol" "$share/prover/theories" "$share/lib" "$share/docs"
cp hol/check.py hol/checkall.py hol/build.py hol/diagnostics.py hol/ct.py hol/ctgiven.py hol/guard.py hol/roundtrip.py hol/library.py hol/application.py hol/units.py "$share/hol/"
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
for file in benchmarks/editloop/*.py; do
  if [ "$file" != benchmarks/editloop/transfer_proof.py ]; then
    cp "$file" "$share/benchmarks/editloop/"
  fi
done
cp hol/editcheck.py hol/editbudget.py hol/edit.json "$share/hol/"
cp benchmarks/native/*.c benchmarks/native/*.h benchmarks/native/*.rs benchmarks/native/*.py \
   benchmarks/native/*.policy benchmarks/native/*.pel "$share/benchmarks/native/"
cp hol/runbench.py hol/runcontrol.py hol/runbudget.py hol/runreport.py hol/runpair.py hol/runreport.html hol/runbench.json "$share/hol/"
mkdir -p "$share/hol/clients" "$share/hol/linux"
cp hol/systems.py hol/language.py hol/commandcheck.py hol/regions.py hol/calls.py hol/atomics.py hol/codegen.py hol/loopcheck.py \
    hol/bulkcheck.py hol/homescheck.py hol/handoffcheck.py hol/fieldcheck.py hol/arenacheck.py hol/veccheck.py \
    hol/modulecheck.py hol/unitcheck.py hol/readcheck.py hol/nestedcheck.py hol/variantcheck.py \
    hol/leancheck.py hol/guidancecheck.py hol/windowcheck.py hol/mutablecheck.py hol/lanecheck.py \
    hol/returncheck.py hol/slotcheck.py hol/mapcheck.py hol/conversioncheck.py hol/samplecheck.py \
    hol/decisioncheck.py hol/forwardcheck.py hol/transfercheck.py hol/groupcheck.py hol/equationcheck.py \
    hol/viewcheck.py hol/fieldviewcheck.py hol/outcomecheck.py hol/scopedcheck.py hol/dispatchcheck.py \
    hol/heapcheck.py hol/gveccheck.py hol/utextcheck.py hol/collectionscheck.py hol/mappedcheck.py hol/scopecheck.py hol/queuecheck.py \
    hol/propagatecheck.py hol/tableviewcheck.py hol/wordvaluescheck.py hol/placementcheck.py \
    hol/cursorscheck.py hol/bloblibcheck.py hol/extentscheck.py hol/guardscheck.py hol/ownedslotscheck.py \
    hol/resultscheck.py hol/stackargscheck.py hol/stackgatecheck.py hol/paircheck.py hol/lendcheck.py hol/rangecheck.py hol/limitcheck.py hol/trycollectcheck.py hol/windowsafecheck.py hol/fifocheck.py hol/handoff_bad.sh \
    hol/linux.py hol/native.py hol/programcheck.py hol/bytecheck.py hol/recordrelay.py "$share/hol/"
cp hol/clients/*.c hol/clients/*.rs hol/clients/*.s hol/clients/*.h hol/clients/*.thy hol/clients/*.policy "$share/hol/clients/"
cp hol/clients/map_take.pel hol/clients/prefix_*.pel hol/clients/transfer.peli "$share/hol/clients/"
cp hol/linux/boot.swift hol/linux/init.go hol/linux/endpoints.go "$share/hol/linux/"
cp prover/theories/obs.thy prover/theories/obsgiven.thy prover/theories/lsehistory.thy "$share/prover/theories/"
cp lib/*.pel lib/*.peli lib/*.steps lib/*.thy lib/*.h "$share/lib/"
mkdir -p "$share/pel/src"
cp pel/src/traces.thy pel/src/commandtraces.thy "$share/pel/src/"
cp prover/theories/trace.thy prover/theories/argv.thy prover/theories/stream.thy "$share/prover/theories/"
cp README.md CONTRIBUTING.md LICENSE "$share/"
cp docs/*.md "$share/docs/"
mkdir -p "$share/hol/baselines" "$share/benchmarks/trial" "$share/benchmarks/revisions"
cp hol/baselines/*.json "$share/hol/baselines/"
cp benchmarks/trial/reference.json benchmarks/trial/reference.py benchmarks/trial/trial.lock \
   benchmarks/trial/command-model.lock "$share/benchmarks/trial/"
cp benchmarks/revisions/reference.json benchmarks/revisions/requirements.py benchmarks/revisions/update.py \
   benchmarks/revisions/changes.lock "$share/benchmarks/revisions/"
for file in benchmarks/trial/*/main.pel benchmarks/trial/*/main.peli benchmarks/revisions/*/main.pel; do
  mkdir -p "$share/$(dirname "$file")"
  cp "$file" "$share/$file"
done
for name in first mask trim reverse records generic \
    checker hilbert upcase count kvwire filekv readframe readstats readpair readtally copyio catio upio wcio linecount head pump errio \
    filecmp filecopy bytecount echoarg regiontouch \
    regionfill regioncopy regionarena atomicfifo atomicrefs firsttab copy exact_copy wordcopy given_signed \
    given_ext chacha20 byteslib wordlib portlib netword signedlib scanlib probes remap conversions samples \
    decisions bufferlib wordbuf slicelib pairbuf packetlib scratch owned recordlib calllib branchlib \
    integerlib looplib composelib packedlib storeslib rangeslib bytefill rangebuf resizelib vectorlib \
    sequencelib reservelib batchlib siblinglib withinlib handoff handoff_bad owner_fields arenas vec vectors \
    vecuse windows nested variants guidance borrows views fieldviews fallible outcomes scoped dispatch \
    freearea firstfit lastfit blocks blockheap growth growing iteration cursors extend utf8 text textlib \
    handles collections wordregion mapped retireid columns mappedblocks heapmap dropmap attempts propagate \
    recordspan tableview wordvalues bloblib blobs checked checkedviews combine extents granules guards lease \
    mapspan ownedslots planes results scopedvalues stackargs stackgate pairlib lendlib slicefns rangelib integers limitlib tickets trycollect unspan windowsafe fifo ring returns mapqueue mapoffer mappoll scoperead scopewrite \
    returns_alt slots rows entries partread partview cutproof units units/entry units/public units/sequence \
    stackread ringread elements searchlib editlib deltaencode deltadecode delta scanwire slotpool orderedmap \
    hashmap mapapi stream ledgercli ledgerservice journal kv mailbox mailrelay recordio recordfile recordpair recordrelay \
    writecursor writepair bytemap kvprotocol kvcli kvlog; do
  mkdir -p "$share/examples/$name"
  for source in "examples/$name"/*.pel "examples/$name"/*.peli "examples/$name"/*.hints "examples/$name"/*.steps \
                "examples/$name"/*.code "examples/$name"/*.proof "examples/$name"/*.lemmas "examples/$name"/pel.toml \
                "examples/$name"/pel.lib.json "examples/$name"/*.law "examples/$name"/*.thy "examples/$name"/pel.pkg.json \
                "examples/$name"/pel.app.json "examples/$name"/entry.c "examples/$name"/README.md; do
    if [ -f "$source" ]; then cp "$source" "$share/examples/$name/"; fi
  done
done
cp examples/README.md "$share/examples/"
cp examples/handoff_bad/expected.tsv examples/handoff_bad/x86.toml "$share/examples/handoff_bad/"
