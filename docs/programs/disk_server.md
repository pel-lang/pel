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
| Keys | `TYPE`, `DEL`, `EXISTS`, `DBSIZE`, `EXPIRE`, `PEXPIRE`, `TTL`, `PTTL`, `PERSIST` |
| Hashes | `HSET`, `HGET`, `HMGET`, `HGETALL`, `HDEL`, `HEXISTS`, `HLEN` |
| Sets | `SADD`, `SREM`, `SISMEMBER`, `SMEMBERS`, `SCARD` |
| Lists | `LPUSH`, `RPUSH`, `LPOP`, `RPOP`, `LLEN`, `LINDEX`, `LRANGE` |
| Sorted sets | `ZADD`, `ZREM`, `ZSCORE`, `ZRANK`, `ZCARD`, `ZRANGE` |
| Transactions | `WATCH`, `UNWATCH`, `MULTI`, `EXEC`, `DISCARD` |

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
milliseconds. `EXEC` samples the clock once. Expiry is lazy, so moving
the clock backward can expose a record again. Stop the writer before
using [the offline exporter](live_archive.md) to remove expired records
and restore a fresh file. Keep the original until you check the result.
Reserve the file's `.new` name and allow only one creator.

## Limits

- Keys can be empty or up to 511 bytes. A string holds at most 262,112
  bytes. Each client has three 256 KiB buffers for input, output and
  queued commands. Framing and queue metadata count toward those limits.
  The reply encoder also reserves working space. A large array may fail
  even when each item fits separately.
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
- Looking up a member can scan the collection. Updating many members
  can take quadratic time. `DBSIZE` visits all records. A slow command
  or disk sync can delay other clients.

The [TCP library](../tcp-service.md) handles partial reads and writes.
The [server tests](../../core/tests/disk_server.py) exercise concurrent
clients, restarts, eviction and backup. The
[watch tests](../../core/tests/watch_cases.py) compare competing edits
with an independent model. The
[interruption tests](../../core/tests/disk_interrupt.py) cover commit
boundaries. None of these tests discharges a proof obligation.
