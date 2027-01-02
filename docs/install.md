# Install Pel

Pel runs on Apple silicon and ARM64 Linux. Build the current development
version from source, or [use a binary distribution](distribution.md)
built from the same source. The extracted `README.md` includes
[offline examples and proof replay](offline.md). A local build takes one
to five minutes.

```sh
git clone https://github.com/pel-lang/pel
cd pel
sh core/build.sh
export PATH="$PWD/bin:$PATH"
pel --version
```

`pel --version` reports a digest of the five native tools and the recorded source revision when available.

To build the tools, install Rust, Go 1.24 or later, Python 3.10 or later
and a C toolchain with `cc` on your path. On macOS you need the command
line tools and SDK. On Linux you need binutils and the libc development files.

Pel writes AArch64 object files and invokes `ld` directly. Ordinary Pel
programs need no C compilation. Use `--host` to add a C adapter.

To use `pel` in new terminals, add the `export` line with the full path to your
shell profile. To update a source checkout, run `git pull` and `sh core/build.sh`.
To remove it, take its `bin` entry out of your profile and save any local work
before deleting the checkout. Other installations can share the cache in
`~/.cache/pel`. For an extracted archive, follow the
[upgrade and removal instructions](distribution.md#upgrade-or-remove).

Now [write a program](programming.md) or [check a whole program](start.md).

## The earlier releases

The releases v0.1.0 and v0.1.1 and the installer at pel.sh are an earlier design
with another language. Its source and documents are at commit
[ae1c5f58](https://github.com/pel-lang/pel/tree/ae1c5f58).
