set -eu
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
mkdir -p target/release
cp hol/check.go hol/artifact.go core/check/input.go core/check/submission.go core/check/constants.go core/check/still.go "$dir/"
go build -trimpath -o target/release/pel-accept "$dir/check.go" "$dir/artifact.go" "$dir/input.go" "$dir/submission.go" "$dir/constants.go" "$dir/still.go"
if [ "${1-}" = --tools ]; then
    cp core/check/receive.go core/check/layout.go "$dir/"
    go build -trimpath -o target/release/pel-receive "$dir/check.go" "$dir/artifact.go" "$dir/input.go" "$dir/receive.go" "$dir/layout.go"
fi
