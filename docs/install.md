# Install Pel

The prebuilt preview runs on Apple silicon. It is tested on macOS 15.
Apple has not notarized these tools. If your Mac requires notarization,
build from source or check with your administrator.

```sh
curl -fsSL https://pel.sh/install | sh
export PATH="$HOME/.pel/current/bin:$PATH"
pel --version
```

The installer writes to `~/.pel`. It leaves your shell configuration alone.
To use Pel in new terminals, add the `export` line to your shell profile.
Run the install command again to update. Keep your own projects outside
`~/.pel/current`. The installer checks the existing files before replacing
them and stops if you have edited them.

## Inspect the installer

You can review the script before running it. It pins the SHA-256 of the
archive built in [CI](https://github.com/pel-lang/pel/actions/workflows/preview.yml)
and checks it before unpacking. You still need to trust the installer itself.

```sh
curl -fsSL https://pel.sh/install -o install.sh
less install.sh
sh install.sh
```

For an offline install, download `install.sh` and `pel-0.1.1-macos-arm64.tar.gz`
from the [same release](https://github.com/pel-lang/pel/releases/tag/v0.1.1)
and run `sh install.sh --archive pel-0.1.1-macos-arm64.tar.gz`.

## Build from source

Install the Xcode Command Line Tools, Rust, Go and Python 3.10 or later.
From the repository root or the unpacked source archive, choose a new
directory for the tools.

```sh
tools="$PWD/build/pel-tools"
sh hol/install.sh "$tools"
export PATH="$tools/bin:$PATH"
```

Continue at `cd "$(mktemp -d)"` in
[Getting started](../README.md#getting-started).

## Uninstall

```sh
curl -fsSL https://pel.sh/install | sh -s -- --uninstall
```

Remove the `export` line if you added it. Uninstalling leaves the build
cache in `~/.cache/pel`, projects and source installations in place.
