#!/bin/sh
set -e
O=build/fir
python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/fir/*.pel examples/fir/*.peli examples/fir/pel.toml $O/
PEL_OLD=0 PEL_LEAF=drive PEL_ISEL=1 PEL_SEP_SECS=${PEL_SEP_SECS:-600} PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I examples/fir/fir.py $O/build/fir
sh examples/fir/x86/check.sh build/fir/build
