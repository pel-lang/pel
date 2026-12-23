set -eu
port=6380 log= size=64 memory=0
while [ $# -gt 0 ]; do
  case $1 in
    --port) port=$2 ;;
    --log) log=$2 ;;
    --rewrite) size=$2 ;;
    --memory) memory=$2 ;;
    *) exit 2 ;;
  esac
  shift 2
done
set -- --port "$port" --maxmemory "$((memory * 1048576))"
if [ -n "$log" ]; then
  set -- "$@" --appendonly yes --appendfilename "$log" \
    --auto-aof-rewrite-min-size "$((size * 1048576))"
fi
exec "$SERVE" "$@"
