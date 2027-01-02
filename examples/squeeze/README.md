# Squeeze blank lines

Keep one blank line from each run. The filter treats LF as the only line
separator and leaves other bytes alone. It uses one 2 KiB array and
remembers whether a blank line has already reached the output.

```sh
printf 'a\n\n\n\nb\n' | pel run examples/squeeze
```

[The loop](main.pel) compacts each block in place. The next output byte
never moves past the byte being read. [The writer](transfer.pel) advances
by the number of bytes accepted and fails if a write makes no progress.

## Check the Linux executable

From the root of the source tree or the extracted kit, choose fresh paths.

```sh
pel build examples/squeeze --static-linux events.pel -o squeeze
pel check events.pel start --process --prefixes --program squeeze --out proof
pel verify proof events.pel start --process --prefixes --program squeeze --python
```

The first command works on either supported host. On Linux AArch64, run
`printf 'a\n\n\n\nb\n' | ./squeeze` to get `a\n\nb\n`.

The compiler exports a Pel model of the requests and builds a static ELF.
Read `events.pel` before accepting it as your specification. The first two
functions describe reads and writes, including retries after interruption.
The remaining functions give the writer and the loop. The model includes
the checks on indices, slice ends and arithmetic. The translation from
application source to this model is open.

A recipient needs the model they chose, the ELF and the proof directory.
They can run the last command without either of the original source files.
The readers check the selected model and the linked bytes from the ELF
entry. For any finite sequence of permitted replies, execution must reach
the next matching request or the corresponding exit request. A short write
can cause another write. An error can leave a prefix on the output.

This claim assumes the ELF loader sets up the protected code and the
zeroed writable array, and Linux follows the modeled call and reply rules.
It leaves the OS, scheduling and eventual termination open. In particular,
a blocked read can wait forever. The proof applies to this static executable.
A hosted build has its own machine obligations.
