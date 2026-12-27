# Install Pel

Pel runs on a Mac with Apple silicon and on ARM64 Linux. There is no package yet,
so you build it from the source. That takes one to five minutes.

```sh
git clone https://github.com/pel-lang/pel
cd pel
sh core/build.sh
export PATH="$PWD/bin:$PATH"
pel --version
```

To build the tools, install Rust, Go 1.24 or later, Python 3.10 or later
and a C toolchain with `cc` on your path. On macOS you need the command
line tools and SDK. On Linux you need binutils and the libc development files.

Pel writes AArch64 object files and invokes `ld` directly. Ordinary Pel
programs need no C compilation. Use `--host` to add a C adapter.

Everything stays in this folder, except a cache of proofs in `~/.cache/pel`. To
use `pel` in new terminals, add the `export` line with the full path to your shell
profile. To update, run `git pull` and `sh core/build.sh`. To remove Pel, delete
the folder.

Now [write a program](programming.md) or [check a whole program](start.md).

## The earlier releases

The releases v0.1.0 and v0.1.1 and the installer at pel.sh are an earlier design
with another language. Its source and documents are at commit
[ae1c5f58](https://github.com/pel-lang/pel/tree/ae1c5f58).
