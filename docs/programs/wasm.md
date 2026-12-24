# Running WebAssembly

[wasm](../../core/examples/wasm.pel) decodes, validates and translates a WebAssembly 1.0 module, and
[wasm_run](../../core/examples/wasm_run.pel) runs it. **Proven for the machine code: whatever the bytes of the module are, the five functions read
and write only the slices that the caller gave them and their own stack frame, and each call comes back.**

- **An endless module is stopped.** `wasm_run` returns for every module and every `fuel`; this is part of the proof. Each
  step takes one from `fuel`, which can be read in the loop `steps`, but no contract counts the steps.
  The contract says that at most `fuel` is left.
- **Not proven:** that a module computes the right result, that each valid module is accepted and
  each invalid one refused, how long a step takes, and anything about the command `wasm_tool`.
- **Trusted:** what [the trust boundary](../../core/README.md#trust-boundary) lists for every proof, among it the model of the processor and
  the kernel of the prover, and that the caller keeps the contracts. The translator is not trusted.
- The proof of the full loop with its 137 instructions takes 21 minutes on a free server with 64
  processors, and took 47 on a busy one. It is not part of the ordinary tests. They prove the other four functions and `wasm_run` with six instructions. The
  daily run proves the full loop, and only it writes [proved.json](../../core/tests/proved.json): hash of source and image, commit and
  date. If the present image is another one, the test run says so in a line with `proved for another`.

```sh
pel build core/examples/wasm_tool.pel wasm --out wasm \
  --room memory=4294967296 --room words=268435456 --room text=268435456
./wasm --steps 1000000000 --pages 256 --depth 100000 program.wasm add 2 40
```

```
wasm_load(m: &mut [u64], work: &mut [u64], s: &[u8]) -> (Reply, usize)
wasm_open(m: &mut [u64], mem: &mut [u8], s: &[u8]) -> (Reply, usize)
wasm_find(m: &[u64], s: &[u8], title: &[u8]) -> (usize, usize)
wasm_call(m: &mut [u64], f: usize) -> (usize, usize)
wasm_run(m: &mut [u64], stack: &mut [u64], mem: &mut [u8], fuel: usize) -> (End, usize)
```

- `wasm_load` checks the whole module and writes a compact form into `m`. It keeps nothing in
  `work`. `Invalid` and `Unsupported` come with the place of the section. `Full` means that a slice is too
  short.
- `wasm_open` clears the memory and sets the globals, the table and the memory of the module. It needs the
  text that was loaded. Another text gives `Invalid`, `Outside` or a module with wrong contents, but no access
  outside the slices. `Outside` means that a segment does not fit. After `Ok` with 1 the start function is
  ready to run.
- `wasm_find` gives the kind of an export (0 function, 1 table, 2 memory, 3 global, 4 none)
  and its number. `wasm_call` prepares a call and gives the number of parameters and the
  type of the result. The arguments go into the first cells of `stack`, and the result
  comes back in the first cell. A 32-bit value must be below 2^32 there. A larger one can give a wrong
  result, but no access outside the memory.
- `wasm_run` runs at most `fuel` steps. After `More` or `Host` the same call goes on. `Done` and
  `Host` come with a number, `Trap` with the reason: 1 `unreachable`, 2 division by zero, 3
  overflow, 4 outside memory, 5 to 7 a wrong entry of the table, 8 no stack left. After a
  trap only a new `wasm_call` runs anything.
- `Host` means that the module called the imported function with that number. Its arguments start at
  `stack[m[FRAME]]`, and the caller puts the result there. The command knows one such function,
  `env.write(at, size)`, which writes bytes to standard output.
- The caller limits the steps, the memory (`mem.len()`) and the depth (`stack.len()`), so no
  module can hang or use up the host. One step does a bounded amount of work, except
  `memory.grow`, which clears the new pages.
- **Instructions that calculate with floating point are checked, but running one ends with `Float`.**
  Loads, stores, constants and the reinterpretation of floats work.
- Memories, tables and globals cannot be shared between modules. The caller can set an
  imported global before `wasm_open`. An imported memory or table is a new one of the declared
  size.
- A function has at most 50,000 locals and 65,519 cells, and a type at most 1000
  parameters. The translated module has at most 2^24 words.
- Later additions to WebAssembly are refused, also the sign extension that compilers use by default.
  With clang, use `-mcpu=mvp`.

The translator is a compiler, and its result is not proven to be right. It does not have to be.
`wasm_load` ends with one pass over the finished table, `finished`, which refuses every word that `wasm_run` could not run
safely. This pass is proven, and `wasm_run` relies on nothing else:

- each cell that an instruction names lies in the largest frame of the module, and every call needs
  room for such a frame;
- each jump leads into the code. Second words and rows of a jump table read as `unreachable`, so every
  word of the code is safe to run;
- return addresses grow down from the far end of `stack`, where no instruction can write.

`module_safe` in [wasm](../../core/examples/wasm.pel) says this for a loaded module, `machine_safe` for a stopped machine. The
caller has four duties: do not change `m` after `wasm_load`, except the value of an imported global (cell
`m[GLOBALS] + 2 * k`); give the same `m`, `stack` and `mem` to every `wasm_run` of one call; write only
the arguments and the answers of host functions into `stack`, inside the frame at `m[FRAME]`; and start
with a call of `wasm_load`. A `stack` shorter than the largest frame gives `Trap` with 8.

[A test](../../core/tests/wasm.py) evaluates the conditions on random modules while they run, and opens them with other
texts. [Another](../../core/tests/wasm_table.c) runs random tables that `finished` accepts, between guard pages.
[A third](../../core/tests/wasm.c) compares random programs with a simple evaluation in C and loads damaged modules.

Time in ms on an M4 Pro for C programs compiled to WebAssembly with clang 22.1.8 `-O2 -mcpu=mvp`,
minimum of 15 to 45 runs on a busy machine (load 63 to 78). wasm3 is commit 28ecb9a, built with `-O3`. Liftoff
is the fast compiler of Node 24.19.0 and TurboFan its optimizing one. This Node has no WebAssembly
interpreter: `--jitless` removes WebAssembly. Pel, wasm3 and C show processor time, Node elapsed time.

| Program | Pel | wasm3 | Liftoff | TurboFan | C |
| --- | ---: | ---: | ---: | ---: | ---: |
| hash loop, 64-bit | 20.5 | 11.8 | 6.7 | 6.2 | 5.5 |
| recursive calls | 12.0 | 15.8 | 3.9 | 1.1 | 1.7 |
| sieve, 4 MiB | 47.2 | 32.6 | 8.1 | 5.1 | 3.1 |
| quicksort of 262,144 numbers | 64.5 | 54.6 | 21.7 | 14.6 | 13.6 |
| matrix product | 29.4 | 19.2 | 2.7 | 1.7 | 1.6 |
| calls through a table | 18.0 | 26.4 | 6.2 | 4.2 | 2.3 |
| CRC-32 with a table | 14.8 | 11.8 | 6.2 | 5.8 | 5.1 |
| random `switch` | 46.8 | 34.8 | 48.2 | 17.6 | 12.3 |
