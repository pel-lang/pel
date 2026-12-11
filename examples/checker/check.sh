#!/bin/sh
set -e
O=build/checker_chk
python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/checker/*.pel examples/checker/*.peli examples/checker/pel.toml $O/
PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I hol/roundtrip.py --quiet examples/checker $O/build
python3 -I hol/roundtrip.py --quiet --attack examples/checker $O/build
