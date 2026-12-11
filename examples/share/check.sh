#!/bin/sh
set -e
O=build/share
python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1], ignore_errors=True)" $O
mkdir -p $O
cp examples/share/*.pel examples/share/*.peli examples/share/pel.toml $O/
PEL_CACHE="$(pwd)/build/cache" python3 -I hol/guard.py ./target/release/pel build $O
python3 -I hol/roundtrip.py --quiet examples/share $O/build
python3 -I hol/roundtrip.py --quiet --attack examples/share $O/build
