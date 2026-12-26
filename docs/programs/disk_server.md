# A persistent server for Redis clients

[`disk_server`](../../core/examples/disk_server.pel) speaks a subset of
RESP2 on IPv4 loopback. It serves several connections with one writer.
The data can be larger than the page cache. The server is written in Pel
and has **no whole-program proof**.

From the repository root, build the server and start it with a new file
in a private directory. The optional third argument limits connections
to 1 through 256, with a default of 32.

```sh
pel build core/examples/disk_server.pel disk_server --out disk_server
mkdir -m 700 demo && ./disk_server demo/data.db 17381 16
```

In another shell, try a transaction on one connection.

```sh
redis-cli -2 -h 127.0.0.1 -p 17381 <<'END'
MULTI
SET visits 40
INCRBY visits 2
HSET account name Ada
RPUSH events login logout
EXEC
GET visits
END
```

Stop the server with Ctrl-C. Run `./disk_server demo/data.db 17381 16`
again and read `GET visits` and `HGET account name`. The answers should
be `42` and `Ada`. There is no authentication or TLS. Use a trusted
machine and disposable data.

## Commands

Send arrays of bulk strings. Keys, fields, members and values can include
zero bytes. A missing string and a present empty string give different
replies. Requests can be pipelined.

| Group | Supported commands |
| --- | --- |
| Connection | `PING`, `ECHO`, `QUIT` |
| Strings | `SET`, `SETNX`, `GET`, `GETDEL`, `APPEND`, `STRLEN`, `MGET`, `MSET`, `MSETNX` |
| Signed 64-bit counters | `INCR`, `DECR`, `INCRBY`, `DECRBY` |
| Keys | `TYPE`, `DEL`, `EXISTS`, `DBSIZE`, `SCAN`, `EXPIRE`, `PEXPIRE`, `TTL`, `PTTL`, `PERSIST` |
| Hashes | `HSET`, `HGET`, `HMGET`, `HGETALL`, `HDEL`, `HEXISTS`, `HLEN` |
| Sets | `SADD`, `SREM`, `SISMEMBER`, `SMEMBERS`, `SCARD` |
| Lists | `LPUSH`, `RPUSH`, `LPOP`, `RPOP`, `LLEN`, `LINDEX`, `LRANGE` |
| Sorted sets | `ZADD`, `ZREM`, `ZSCORE`, `ZRANK`, `ZCARD`, `ZRANGE` |
| Transactions | `WATCH`, `UNWATCH`, `MULTI`, `EXEC`, `DISCARD` |
| Pel maintenance | `PELSWEEP` |

`SET` supports `NX` or `XX`, `GET`, and one of `EX seconds`,
`PX milliseconds` and `KEEPTTL`. Expiry commands take a key and a
duration. List pops remove one element. `ZADD` takes score and member
pairs without flags. `ZRANK` returns the zero-based rank. `ZRANGE` takes
inclusive indexes and an optional `WITHSCORES`. Equal scores sort by
member bytes. Scores are binary64 values. The server accepts infinities,
rejects NaNs and returns `0` for either sign of zero. Redis can return
`-0`. Negative indexes count from the end.

Use a client that can skip negotiation and database selection. The server
has one database. It has no inline protocol, RESP3, scripting, replication
or Redis file compatibility.

## Iterate over live keys

Use `SCAN 0 [COUNT n] [TYPE kind]` to start. The reply is an array of
two items, a decimal cursor as a bulk string and an array of keys. Send
the returned cursor in place of `0` on **the same connection**. Repeat
the filter on every call. Stop when the cursor is `0`, even if the last
page contains keys. An empty page can have a nonzero cursor.

For example, to list hashes, keep one interactive client open and start
with `SCAN 0 COUNT 20 TYPE hash`. If the cursor is `123`, the next
command is `SCAN 123 COUNT 20 TYPE hash`.

- `COUNT` defaults to 10. Use a positive decimal integer up to
  9,223,372,036,854,775,807. After seeking past the saved position, the
  server inspects at most 64 new stored rows per call. Expired and
  filtered rows also use this allowance. A full page at the end
  requires one more call to discover the end.
- `TYPE` accepts `string`, `hash`, `set`, `list` and `zset`. Each
  option may occur once, in either order. `MATCH` is unsupported.
- Each connection holds one position. A successful start replaces the
  old position. Each successful continuation consumes its cursor.
  After 60 seconds, on another connection or after a successful use,
  the cursor gives `ERR stale cursor`. A clock reading earlier than
  the saved time also invalidates the position. Start again with `0`
  after reconnecting.
- A walk follows unsigned byte order. Each call resumes strictly after
  the last key **inspected**, including a key that expired or was
  filtered out. Deleting that key preserves the next key's place.
  Changes ahead of the position can appear in the walk. Changes at or
  behind it are skipped. Each page reads the current tree and clock,
  so a walk across calls has no fixed snapshot.

Within `EXEC`, a scan sees earlier edits in the queue. Scans share a
budget of 64 rows per transaction. Each syntactically valid scan reserves
its count, capped at the remaining budget, even if the tree ends sooner.
With no budget left, a further scan returns an error in the result
array. Only the final position survives a successful transaction.
Discard, watch conflict and rollback preserve the preceding position.

## Collect expired records

`PELSWEEP count [after-key]` is a Pel extension. Use it to free space for
later writes while the server is running. Expiry stays lazy until a client
requests a sweep. The B-tree can reuse freed pages. Sweeping never
shrinks the file.

Choose a count from 1 through 16. Start with `PELSWEEP 8`. The four
items in the reply are the resume position, the number of stored rows
examined, the number removed and the number of expired rows too large
to remove. The position is the last key examined when the count is
reached, even when the sweep just deleted it.
If the first item is `visits`, continue with `PELSWEEP 8 visits`.
Stop on a null bulk string. An empty bulk string is a real key, so
continue with `PELSWEEP 8 ""`. A full batch can require one extra call
to discover the end.

The position is a binary key. Any client can resume strictly after it,
even across a restart. A sweep leaves `SCAN` tickets alone. Each call
samples the clock once and visits the current tree in unsigned byte
order. A write or expiry behind the position waits for the next walk.
There is no snapshot across calls.

- The [store](timed_store.md#collect-expired-records-in-batches) reads a
  header for each examined row. An expired record can be removed if its
  encoded value fits in 262,160 bytes, including the 16-byte header.
  All values written by this server fit. Larger expired records from
  another timed store client are counted and skipped. Use a store client
  with more scratch space to collect them. The offline exporter also
  requires each payload to fit in 256 KiB.
- A successful sweep commits all its deletions together. They remain
  deleted if the clock moves backward. A watch that first saw a removed
  key present conflicts even after such a rollback. A watch that first
  saw it missing stays clean. As with other writes, a failed commit can
  leave the outcome unknown.
- Inside `MULTI`, a sweep with the right argument count gives an error
  immediately and leaves the queue intact. A wrong argument count still
  makes `EXEC` abort. Run maintenance as a separate request. A sync can
  still delay other clients.

## Conditional edits

Watch a key **before** reading it. For example, to change `visits`
from 42 to 43, start with these commands in an interactive client.

```text
WATCH visits
GET visits
```

If the read gives anything other than 42, use `UNWATCH` and stop.
Otherwise, send the edit on the same connection.

```text
MULTI
SET visits 43
EXEC
```

Here a successful `EXEC` returns an array containing `OK`. A conflict returns
a RESP2 null array (`*-1`) and runs none of the queued commands. Start
again from `WATCH` and read the latest value before retrying.

A write to a watched key by any connection counts, including a same-value
`SET`, a change followed by restoration, or creation and deletion of a
missing key. The [writer](../../core/examples/kv_watch.pel) compares
exact key bytes and invalidates watches only after the batch commits.
An unsuccessful `SET NX`, a discarded queue and an undone batch leave
other clients' watches intact. The earliest live expiry among the watched
keys also causes a conflict if reached by the clock sample at `EXEC`.

Repeated `WATCH` calls add keys. `UNWATCH` before `MULTI` clears them.
Inside `MULTI`, `WATCH` gives an error and `UNWATCH` is queued, so it
cannot cancel a conflict. Finishing a transaction with `EXEC` or
`DISCARD` clears all watches on that connection. Without a transaction,
both commands return an error and keep the watches. An `EXEC` with extra
arguments instead aborts immediately and clears them. New connections
always start without watches.

## What a reply means

The server commits a command or an entire `EXEC` before sending its
result. A queued command only lives on that connection. An unknown
command, wrong argument count or full queue makes `EXEC` discard the
transaction. An ordinary execution error such as a type error appears
in the result array. Other commands in that transaction can still
succeed. If the combined response or the storage batch exceeds a limit,
the server undoes the batch.

After a lost connection or an I/O error, a command without a reply may
already have committed. Read the state before retrying a non-idempotent
operation. A fatal storage error stops the server. Tests interrupt writes
and restart the process. They do not establish power-loss safety.

The [timed store](timed_store.md) holds absolute deadlines in Unix
milliseconds. `EXEC` samples the clock once. Moving the clock backward
can expose an expired record that remains on disk. To compact the file,
stop the writer and use [the offline exporter](live_archive.md) to
restore live records to a fresh file. Keep the original until you check
the result. Reserve the file's `.new` name and allow only one creator.

## Limits

- Keys can be empty or up to 511 bytes. A string holds at most 262,112
  bytes. Each client has three 256 KiB buffers for input, output and
  queued commands. Framing and queue metadata count toward those limits.
  The reply encoder also reserves working space. A large array may fail
  even when each item fits separately.
- Each connection reserves 530 bytes for its scan position. The server
  [seeks by key](timed_store.md) once per page and reads only record
  headers. A scan holds no B-tree cursor or snapshot across requests.
- Each connection reserves about 8 KiB for 16 distinct watched keys.
  Duplicates take no extra slots. Exceeding this limit or watching an
  oversized key gives an error and blocks the next transaction from
  committing. Use `UNWATCH` and start over with a smaller set. Writes
  can scan up to 16 names per client while watches are active.
- The B-tree has 4 MiB for pages. Each collection occupies one record
  of up to 256 KiB including its internal lengths and scores. Hashes,
  sets and lists use [length-prefixed data](../packed.md). A sorted
  member takes its bytes plus a four-byte length and an eight-byte
  binary64 score. Both numbers are little-endian.
- `SADD`, `SREM`, `HSET` and `HDEL` use [indexed batches](../packed-batches.md)
  for 16 or more edits. Each `HSET` pair counts once. With `r` stored entries
  and `m` edits this takes `O((r + m) log(m + 1))` name comparisons. Smaller
  requests use direct scans. The server reserves 1,223,328 bytes once for
  batches, shared by all clients. Two 256 KiB buffers hold the packed edits
  and result. Each edit needs 16 more bytes, with at most 43,690 edits
  because even an empty bulk string takes six bytes on the wire.
- Looking up a member can scan the collection. Updating many sorted set
  members can take quadratic time. `DBSIZE` visits all records. A slow
  command or disk sync can delay other clients.

The [TCP library](../tcp-service.md) handles partial reads and writes.
The [server tests](../../core/tests/disk_server.py) exercise concurrent
clients, restarts, eviction and backup. The
[scan tests](../../core/tests/keywalk.py) compare each page with a sorted
model while a second client changes the tree. The
[watch tests](../../core/tests/watch_cases.py) compare competing edits
with an independent model. The [sweep tests](../../core/tests/expiry_sweep.py)
check physical deletion, page reuse and resumption across edits. The
[interruption tests](../../core/tests/disk_interrupt.py) cover clock
rollback and commit boundaries. None of these tests discharges a proof
obligation. The [build report](../build-obligations.md) lists extended
call frames in `sweep_command` and `timed_sweep` among the obstacles
to a machine-code proof.
