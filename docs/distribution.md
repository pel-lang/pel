# Pel binary distributions

A distribution contains the native tools, libraries, proof inputs, two independent proof readers, the license notices, a [programming guide](programming.md) and runnable examples. You can move the entire extracted directory, including to a path with spaces. Keep its files together. You need a POSIX shell and Python 3.10 or later with its standard library. Git, Rust and Go are unnecessary on the user's machine.

| Host | Archive target | Required for ordinary builds |
| --- | --- | --- |
| Apple silicon macOS | `aarch64-apple-darwin` | Command Line Tools with the macOS SDK, `xcrun` and `ld` |
| ARM64 GNU/Linux | `aarch64-unknown-linux-gnu` | GNU `ld`, glibc, its development files including `Scrt1.o`, `crti.o` and `crtn.o`, and `/lib/ld-linux-aarch64.so.1` |

The bundled examples need no C compiler. Install `cc` for C adapters and a C toolchain including an assembler for hosted builds. Use a system compatible with the native tools in the archive. The macOS readers built with Go 1.25.5 require macOS 12 or later. The Linux tools target glibc. Allow working space in your temporary directory for proof generation.

## Check the download

Obtain the archive digest through a trusted channel. Compare it with `shasum -a 256 "$archive"` on macOS or `sha256sum "$archive"` on Linux. The accompanying checksum file and the embedded manifest detect accidental changes. Neither authenticates its own publisher.

An independently obtained copy of `tools/distribution/package.py` from the same release can check the archive offline before extraction. Set `archive` to the downloaded file and `checker` to the trusted copy. Extract into a new directory.

```sh
python3 -ISB "$checker" --check "$archive"
mkdir "Pel tools"
tar -xzf "$archive" -C "Pel tools"
cd "Pel tools"/pel-*
python3 -ISB tools/distribution/package.py --check .
kit="$PWD"
export PATH="$kit/bin:$PATH"
pel --version
```

Check the extracted tree before use. You can repeat this check after
running Pel. It compares names, contents and permissions. The installation
can be read-only. Pel stores model proofs and build answers in
`~/.cache/pel` by default. Set `PEL_CACHE` to another directory or `0` to
disable this cache. The first proof can take longer.
The optional checker written in Pel (`--records`) uses a temporary directory
and needs `cc` on macOS.

Open `README.md` at the top of the extracted folder for a project with local modules, a checked packet reader and portable replay. Copy the examples to your own directory before editing. For a new terminal, set `kit` to the full path of the installation and repeat the `export` command.

## Upgrade or remove

Keep projects, expected declarations, objects, executables and proofs outside the installation. Extract and check each upgrade in a fresh directory, even when two development builds have the same archive name. To relocate an installation, move the entire extracted directory.

Set `kit` to the new absolute path and replace the old `bin` entry in your shell profile. In a new terminal, run `command -v pel` and `pel --version`. Try your programs and replay their proofs. A compact proof can depend on the old toolchain's definitions. Keep the previous installation until you have checked the replacement. You can switch back by restoring its path.

To uninstall, set `kit` to the absolute path of the installation you want to remove. Remove its `bin` entry from your profile. From outside that directory, run `python3 -ISB "$checker" --check "$kit"` with the trusted checker for that release. If the check fails, look for added or changed files and save your work elsewhere before trying again. Delete only the checked installation directory. Leave the cache in place for other installations.

## Build and check a program

In an empty directory outside the installation, save this as `main.pel`.

```pel
use io: write_all;

pub fn difference(a: usize, b: usize) -> usize
    ensures a >= b ==> result == a - b,
        a < b ==> result == b - a
{
    if a > b { return a - b; }
    return b - a;
}

fn main() -> error with io {
    if difference(2, 9) != 7 { return 1; }
    write_all(1, "ok\n")?;
    return 0;
}
```

```sh
pel build . --objects objects -o demo
./demo
pel run .
pel check . difference --out proof
```

Both runs print `ok`. To check the proof independently, save the declaration you intend to accept as `expected.peli`.

```pel
fn difference(a: usize, b: usize) -> usize
    stack 0
    ensures a >= b ==> result == a - b, a < b ==> result == b - a;
```

```sh
pel verify proof expected.peli --object objects/pel.program.o --program demo --python
```

This command uses both the Go and Python readers on the offline evidence. Supply your own declaration, object and executable when receiving a proof from someone else. The proof covers `difference` under this declaration and the machine model. The rest of the program stays open.

The Pel license is in `LICENSE`. Notices from the build toolchains are in `licenses/go` and `licenses/rust`.

## Build an archive from a source checkout

On the target machine, use a clean checkout and the source build prerequisites. Keep the same Rust and Go toolchains on the path for packaging so their standard library notices match the tools.

```sh
sh core/build.sh
python3 -ISB tools/distribution/package.py --output dist
```

The builder uses the workspace version and the native target for the archive name. It writes a `.tar.gz` archive and its `.sha256` sidecar. For version 0.2.0 and later, including development builds, `target/release/toolchain.json` must match the workspace version, recorded revision and five native binaries. The builder verifies the archive before moving it to the output directory. Identical inputs with the same Python and zlib produce the same archive bytes regardless of input timestamps or output path. Compiling the native tools is a separate step.

To test your own build, run `python3 -ISB tools/distribution/test.py`. It packages twice, checks the offline links, runs a copied project and replays a proof after moving the second installation. It checks that the program still runs after both temporary installations are removed.

To test an upgrade, run `python3 -ISB tools/distribution/test.py --upgrade "$previous" "$archive"` with two different trusted native builds and their adjacent checksum files. The test runs each trusted kit, including the previous kit’s own inventory checker. Both kits must support the packet example and its linked proof. Their lists of bundled examples and libraries can differ.
