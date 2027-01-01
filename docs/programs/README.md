# Programs in Pel

They exist to try the language on real tasks. Look at the last column before you use one: most are
tested against other programs, and only some are proved, often in part.

| Program | What it does | Proof |
| --- | --- | --- |
| [Remove NUL bytes](../../examples/denul) | filter a file or stream in place | output length, order and preservation of the buffer tail in `compact` |
| [ELF header count](../../examples/phnum) | read the program header count in little-endian ELF32 and ELF64 | the caller's result through a direct call |
| [Reading JSON](json.md) | text to a tape of values, numbers to the nearest double | the values are those of the text |
| [Tail](tail.md) | keep the last lines of a stream in reusable blocks | pool creation and handle checks |
| [Sort lines](sort_lines.md) | sort a file by byte value and optionally drop duplicates | none |
| [Running counts](tally.md) | count occurrences of each line in a growing map | storage sizes, hashing and slot movement decisions |
| [Distinct lines](distinct.md) | keep the first copy of each line in a byte set | none |
| [JSON Lines](json.md#selecting-values-from-json-lines) | extract a nested value from each line | no proof of the stream processor |
| [A key-value store](store.md) | hash table and records in memory that the caller owns | contents after each call |
| [A persistent server](disk_server.md) | Redis clients, five data types, transactions and an on-disk B-tree | no proof of the server |
| [The cache server](server.md) | a server for Redis clients, with a log, scripts and TLS | reading requests, writing replies, SET and GET; not the server as a whole |
| [LZ4](lz4.md) | compress and decompress | reading is memory safe |
| [Zstandard](zstd.md) | decompress | reading is memory safe |
| [Running WebAssembly](wasm.md) | check, translate and run a module | memory safe, and an endless module is stopped |
| [The proof checker](checker.md) | Pel's own checker, in Pel | its functions, not yet the whole program |
| [A network stack](network.md) | ARP, ICMP, UDP and TCP | memory safe without TCP |
| [Queries over columns](columns.md) | filter, join, group and sort tables | reading the query |
| [Compare two files](cmp.md) | compare regular files or streams | equal pairs of input blocks on success |
| [Notes](notes.md) | lines in a file that survive a crash | none; tested by stopping it at every write |
| [Read a log](read_log.md) | inspect a closed log or extract a range of notes | none for the command |
| [Look up keys](lookup.md) | replay a notes file and answer key requests | none for the command |
| [An ordered store](btree.md) | a B-tree with atomic batches and binary backups | no proof of the tree |
| [Compact a timed store](live_archive.md) | export live entries at a fixed cutoff and restore into a new tree | none |
| [Import JSON Lines](json.md#importing-json-lines-into-a-b-tree) | load a stream into the store in one transaction | none |
| [Incremental copies](tree_diff.md) | apply changes between two snapshots to a copy of the first | none |
| [Compressed backups](backup.md) | save and check an ordered store through an LZ4 stream | no proof of the pipeline |
| [Regular expressions](regex.md) | search in linear time | none |
| [Encryption and TLS](crypto.md) | ChaCha20-Poly1305, X25519, Ed25519, TLS 1.3 | none for these; not for real data |
| [Matrix product](matrix.md) | integers of 32 bits, exact | the result is the product |
| [Fourier transforms](fourier.md) | integers, exact | none |
