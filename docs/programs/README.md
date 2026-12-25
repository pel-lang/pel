# Programs in Pel

They exist to try the language on real tasks. Look at the last column before you use one: most are
tested against other programs, and only some are proved, often in part.

| Program | What it does | Proof |
| --- | --- | --- |
| [Reading JSON](json.md) | text to a tape of values, numbers to the nearest double | the values are those of the text |
| [A key-value store](store.md) | hash table and records in memory that the caller owns | contents after each call |
| [The cache server](server.md) | a server for Redis clients, with a log, scripts and TLS | reading requests, writing replies, SET and GET; not the server as a whole |
| [LZ4](lz4.md) | compress and decompress | reading is memory safe |
| [Zstandard](zstd.md) | decompress | reading is memory safe |
| [Running WebAssembly](wasm.md) | check, translate and run a module | memory safe, and an endless module is stopped |
| [The proof checker](checker.md) | Pel's own checker, in Pel | its functions, not yet the whole program |
| [A network stack](network.md) | ARP, ICMP, UDP and TCP | memory safe without TCP |
| [Queries over columns](columns.md) | filter, join, group and sort tables | reading the query |
| [Notes](notes.md) | lines in a file that survive a crash | none; tested by stopping it at every write |
| [An ordered store](btree.md) | a B-tree in one file | none |
| [Regular expressions](regex.md) | search in linear time | none |
| [Encryption and TLS](crypto.md) | ChaCha20-Poly1305, X25519, Ed25519, TLS 1.3 | none for these; not for real data |
| [Matrix product](matrix.md) | integers of 32 bits, exact | the result is the product |
| [Fourier transforms](fourier.md) | integers, exact | none |
