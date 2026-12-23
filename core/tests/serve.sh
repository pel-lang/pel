set -eu
port=6380 log= size=64
while [ $# -gt 0 ]; do
  case $1 in
    --port) port=$2 ;;
    --log) log=$2 ;;
    --rewrite) size=$2 ;;
    --memory) ;;
    *) exit 2 ;;
  esac
  shift 2
done
if [ -n "$log" ]; then exec "$SERVE" "$port" "$log" "$size"; fi
exec "$SERVE" "$port"
