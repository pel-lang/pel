#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sh hol/tools.sh
exec python3 -I -B hol/ga.py "$@"
