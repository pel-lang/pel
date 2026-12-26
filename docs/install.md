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

It needs Rust, Go 1.24 or later, Python 3.10 or later and a C compiler. If one is
missing, the build names it and says where to get it.

Everything stays in this folder, except a cache of proofs in `~/.cache/pel`. To
use `pel` in new terminals, add the `export` line with the full path to your shell
profile. To update, run `git pull` and `sh core/build.sh`. To remove Pel, delete
the folder.

Next: [the first function and the first program](start.md).

## The earlier releases

The releases v0.1.0 and v0.1.1 and the installer at pel.sh are an earlier design
with another language. Its source and documents are at commit
[ae1c5f58](https://github.com/pel-lang/pel/tree/ae1c5f58).
