# The cache server

[server](../../core/examples/server.pel) is a cache server for ordinary Redis clients,
and [cache](../../core/examples/cache.pel) is its store. The functions that read a
request and write replies have proofs. They stay inside their buffers for any
request below 2^63 bytes. If the parser accepts a request that starts with `*`,
the used bytes are exactly one request in the Redis format (the contract, but
not `redis-server`, allows leading zeros in a length), and the command and
its first argument are where the format puts them. Later arguments are proved
to lie inside the request. An integer or bulk reply reads back as the value it
was written for. The proofs do not promise that every valid request is
accepted, and they say nothing about the text of errors or about the limits of
Redis on lengths. The proven `redis_serve` and `store_*` above stay as they are.

`cache_serve` has a proof for the outside of every request: it stays inside its
buffers, keeps the invariant of the store below, and writes one well-formed
reply or none. A reply is an integer of 64 bits with a sign, a bulk string, the
nil reply, one line without a line break inside, or an array of bulk strings and
nil replies. The contract follows the text of the protocol and does not exclude
leading zeros, which some clients refuse; the server never writes them. It
never uses more bytes than the request has, and it refuses a request of 2^32
bytes or more. The proof covers the parser and every command that `cache_serve`
answers, and nothing in it is assumed. It does not say what the other commands
do: a count, a sum or a deadline could be wrong and the proofs would still hold.

`GET` returns exactly the stored value. These clauses hold for a request that
`asks` accepts: an array of the right length whose lengths have no leading
zeros and are at most 512 MB, with the name of the command in upper or lower
case.

- If `SET key value` gets a reply that starts with `+`, a live record without
  a deadline holds exactly these bytes under this key.
- If the store holds a live string under the key, a reply to `GET key` is
  exactly this value. The value plus 32 bytes must fit into the largest
  allowed reply.
- Every reply to `GET key` that is not nil comes from a live record of this
  key: it is the value, or an error line. If there is no such record, the reply
  is nil.
- The used bytes are the whole request. A result of `(0, 0)` is no reply: the
  buffer for the reply was too small, and `t[ROOM]` says how much is needed.

`store_then_ask` in [set_get.pel](../../core/tests/set_get.pel) turns this into one claim
about two requests, and that claim is what the image exports. It starts from an
empty store and sends the two requests in `s`, below 1 MiB together:

> If `s` holds `SET key value` and then `GET` of the same key, the first reply
> starts with `+`, and there is a second reply, then the second reply is the
> value in the first request, byte for byte.

A recipient builds the statement from the declaration, not from the source. `h`
is the memory before the call and `rest` the memory after it, `r 4` and `r 5` are
place and length of `s`, `r 6` and `r 7` of the replies, and `answer` and
`answer1` are the lengths of the two replies:

```
spec_both h (r 4) (r 5) = 1 ==> ~(answer = 0) ==> rest (r 6) = 43 ==>
~(answer1 = 0) ==>
spec_echoes rest (r 6 + 1024) (DIFF (r 7) 1024) answer1 h (r 4) (r 5) = 1
```

A second part says that the replies come:

> From an empty store with at least `64 * record` bytes of memory, `SET key value`
> is answered with `+OK`, and `GET` of the same key with the value, byte for byte.

`record` is the bytes of key and value plus 32, rounded up to a multiple of 8. The
second reply also needs room: the buffer for both replies has at least 2048 bytes,
and at least the value plus 1056.

For `SET user:1 hello` and `GET user:1` the record has 48 bytes. So `64 * 48`, or
3072, bytes of memory and 2048 bytes for the replies are enough, and there both
replies come. For this pair the limits are exact: with 3071 bytes of memory the `SET` is
refused, and with 2047 bytes for the replies the second one does not come. For
other pairs the replies may come outside the conditions, too. The memory may have
at most 2^61 - 4 bytes.

`serve_all` in the same file is a claim about any number of requests. It opens an
empty store and calls `cache_serve` once for each request in `s`, below 1 MiB
together. Each request is a `GET` with one key or a `SET` with a key and a value, in
the usual form of an array whose lengths have no leading zeros. The last one is a
`GET`.

> If all requests were served, the last reply is the value of the last `SET` with
> the same key before it, byte for byte, or the nil reply if there is none.
>
> All requests are served if `s` has at most 1/128 of the memory, the reply buffer
> has at least 1024 bytes more than `s`, and the memory has at most 2^60 bytes.

An example: 8 KiB of requests are all served with 1 MiB of memory and 9 KiB for the
replies. Each earlier `GET` is covered, too, because the claim also holds for the text
that ends with it.

The claim has no condition on the keys and values. So it covers a `SET` over an old
value of another length, a key that comes back after many others, keys that share a
place in the index, and an index that grows. Its first part also holds when old
records are moved to make room.

What it leaves out:

- Every reply goes to the start of the buffer, so only the last one is there at the
  end. `serve_all` stops at the first request without a reply and at the first error.
- It says nothing if any other command stands in the text, such as `DEL` or `EXPIRE`,
  not even about the requests before it.
- All requests stand complete in one buffer. A real client sends them in pieces over
  a connection, and requests of other clients come between them. The next claims are
  about that.
- The clock stands still, and nothing is evicted, because the store is opened with
  `noeviction`.
- The length in front of a value could have leading zeros, here and in the claim about
  two requests. The server never writes them.

Four more functions in the file say what stays true about a key from one call to the
next, for any store that is in order (`sound`). They take a key and a value and use
three statements about them:

- `gone`: the store has nothing under the key.
- `only`: if it has something under the key, it is the value.
- `has`: it has exactly the value, until a given time.

`empty` opens a store. The key handed to it is `gone` there, whatever its bytes are.
`next_call` is one call of `cache_serve`:

> The store is in order after every request, whatever its bytes are.
>
> `SET key value` answered with `+OK` makes `has` and `only` true. Refused, it keeps
> `gone` and `only`, and `has` with the policy `noeviction`.
>
> A `GET`, and a `SET` of another key, keep `gone` and `only`, also when keys are evicted,
> and `has` with the policy `noeviction`.
>
> A `GET` gives the value or the nil reply if `only` holds, the value if `has` holds,
> and the nil reply if the key is `gone`.

The second and the third can fail for one reason each: a value longer than the largest
allowed reply gives an error, and with too little room in the reply buffer there is no
reply. `later` moves the clock: `gone` and `only` stay, and `has` stays until its time
and then becomes `gone`. `swept` is one call of `cache_sweep`, with which the server
removes expired records between requests: it keeps all three, for any key.

`next_call`, `later` and `swept` require a store in order. That holds after `empty` and after each
of these calls, as long as nobody else writes into the two slices of the store. So the
claims can be put together over any number of calls. With a policy that evicts, the server
can forget a key, but it does not answer with a value other than the last one.

Only a part of this is exported. A recipient without the source can check the claims of
`empty` and `call_about`. The second is small: `call_about` serves any number of requests
from an empty store, of any kind, with a sweep after each. The store is in order after
them and the last reply has a valid form. `next_call`, `later` and `swept` are functions
inside the image of `call_about`. The kernel checks their contracts in the same proof, but the exported
theorem does not repeat them, because an exported function can have only four slices. To
rely on the large claim, read their contracts in the source and check the proof of the
image.

What they leave out:

- They say nothing about a key after any other command than these two, only that the
  store stays in order.
- `has` with an end needs a command that sets one, such as `SETEX`. None has such a claim
  yet.
- `swept` does not promise that anything is removed, and says nothing about the entries
  for the log.
- They are about `cache_serve` and `cache_sweep`. The loop of the server that calls them,
  and the commands above `cache_serve`, have no such claim yet.
- If a `SET` is refused for lack of memory, keys that the policy removed before stay lost.
  Redis does the same.

The image contains `cache_serve` with every command it runs, and no function
body is replaced. `set_then_get` is the general step inside the proof: it starts
from any store with the invariant below, and the value plus 32 bytes must fit
into the largest allowed reply.

What the claim does not say:

- Outside the sizes above it does not promise that a reply comes, only what the
  second one is if both come. A record above 1/64 of the memory is refused. With
  1 MiB that is about 16 KB.
- Both claims start from an empty store and know only `GET` and `SET key value`.
- It says nothing about the other commands. Their contracts keep the store and
  the form of the replies. `SETEX` could store a wrong deadline and all proofs
  would still hold.
- The server calls `cache_serve` through `serve_more` and `session_serve`. These
  have no proof, and they also hold the commands on hashes, lists, sets, sorted
  sets and streams. The socket host, `MULTI`, the inline form of a request, the
  log and a restart are outside, too.
- The functions need more registers than there are, so the image has a stack
  bound of 4096 bytes. The server uses its own image with a bound of 12288.

A record has a type in the second byte of its state. Strings have type 0.
`typed` reads it, and `cache_store` writes a record with another type, without
a proof. The string commands answer `WRONGTYPE` for such a record.

`cache_open`, `cache_find`, `cache_drop` and `cache_clear` have proofs, with
every function they call. They rely on an invariant of the store:

- Records follow each other from the oldest to the newest position without
  overlap.
- The chain of a bucket goes from newer to older records and holds exactly the
  live records of that bucket.
- No two live records have the same key.
- The counts of keys, bytes and deadlines are exact.

An empty store has the invariant, and the other three functions keep it. After
`cache_drop` no live record has the key. Every other live record is still live,
with the same key, value and deadline, and no record is new. The result is
false if the key was missing or its deadline had passed. `cache_find` returns
the place of the live record with the key. If there is none, or if its deadline
has passed, it returns `m.len()`, and an expired record is gone.

The functions that free space, `step`, `clean` and `evict`, also keep the
invariant. Each live record afterwards has a live record before with the same
key, value and deadline.

`cache_put` keeps the invariant. If the result is true, a live record has the
key, and every such record has exactly the given value and deadline and is a
string. In both cases each other live record was live before with the same key,
value and deadline. The contract does not yet say which records are gone. The
result is true if `ample` holds: the record is at most 1/64 of the capacity, live
records stay below 7/8 of it, and there is so much space behind the last record
that nothing has to be moved. The result is false if the record is larger than
1/64 of the capacity, if live records would pass 7/8 of it, or if one call
cannot free enough space. The code removes the old record of the key only after
these checks.

Before each command `cache_serve` calls `cache_grow`, which splits buckets while
there are more keys than buckets. It keeps the invariant. Every live record
stays live at the same place with the same key, value, deadline and type, and no
record appears. If the table cannot grow, chains get longer and nothing else
changes. `cache_expire` and `cache_room` keep the invariant, and their contracts
say no more. `cache_sweep` removes expired records. It keeps the invariant, every
live string stays, and no record appears. **`cache_store` has no proof yet**, and
no contract says what the log contains.
`core/tests/cache.c` checks the invariant between random commands.

- Strings: `GET`, `SET` with `NX`, `XX`, `IFEQ`, `IFNE`, `IFDEQ`, `IFDNE`, `GET`,
  `EX`, `PX`,
  `EXAT`, `PXAT` and `KEEPTTL`, `SETNX`, `SETEX`, `PSETEX`, `GETDEL`, `GETSET`,
  `GETEX`, `DELEX`, `MGET`, `MSET`, `MSETNX`, `MSETEX`, `INCR`, `DECR`,
  `INCRBY`, `DECRBY`, `INCRBYFLOAT`, `APPEND`, `STRLEN`, `GETRANGE`, `SUBSTR`,
  `SETRANGE`, `LCS`, `DIGEST`.
- Bits: `SETBIT`, `GETBIT`, `BITCOUNT`, `BITPOS`, `BITOP` with `AND`, `OR`, `XOR`,
  `NOT`, `DIFF`, `DIFF1`, `ANDOR` and `ONE`, `BITFIELD`, `BITFIELD_RO`.
- Counting distinct elements: `PFADD`, `PFCOUNT`, `PFMERGE` and `PFDEBUG`. The
  stored bytes are those of Redis, sparse form included, and so is every count.
- Keys: `DEL`, `UNLINK`, `EXISTS`, `TOUCH`, `TYPE`, `EXPIRE`, `PEXPIRE`,
  `EXPIREAT`, `PEXPIREAT`, `EXPIRETIME`, `PEXPIRETIME`, `TTL`, `PTTL`, `PERSIST`,
  `RENAME`, `RENAMENX`, `COPY`, `SCAN` with `MATCH`, `COUNT` and `TYPE`, `KEYS`,
  `RANDOMKEY`, `OBJECT`, `DBSIZE`, `FLUSHDB`, `FLUSHALL`, `SORT`, `SORT_RO`, and
  `DEBUG` with `SET-ACTIVE-EXPIRE` and `OBJECT`, which is always allowed, and
  `MEMORY USAGE`, which counts the record of the key and its blocks in the pool.
- Positions: `GEOADD`, `GEOPOS`, `GEOHASH`, `GEODIST`, `GEOSEARCH`,
  `GEOSEARCHSTORE`, `GEORADIUS`, `GEORADIUSBYMEMBER` and their `_RO` forms.
  **Neither these commands nor the ones that count distinct elements have a proof.**
- Moving values: `DUMP` and `RESTORE`, in both directions with Redis 8.6.0.
- Transactions: `MULTI`, `EXEC`, `DISCARD`, `WATCH`, `UNWATCH`.
- Connections: `PING`, `ECHO`, `SELECT 0`, `QUIT`, and what `redis-cli` and
  `redis-benchmark` need from `CLIENT`, `CONFIG GET` and `COMMAND`. `COMMAND` has
  `COUNT`, `GETKEYS`, `LIST` without `ACLCAT`, and `INFO` with the flags and key
  positions of each command. `INFO` leaves the ACL categories, tips and
  subcommands empty. `DOCS` answers an empty list. `server.c` refuses `HELLO`,
  so its clients stay on RESP2. `serve.pel` accepts it.

`cache_serve` answers one request. It returns the length of the reply and the
number of bytes it used.

- `(0, 0)` means wait. A header word says how many bytes the request needs at
  least, or how much room the reply needs. The store is unchanged.
- `(n, 0)` means send the reply and close: a protocol error or `QUIT`. Input
  that no further byte can make valid is an error at the latest at the end of
  its line or string. Redis reports many of these errors later.
- A request or a reply above the limit of the host gets an error.

The commands lie in layers. `cache_serve` in [server](../../core/examples/server.pel) knows
the first group of commands. `serve_more` in [commands](../../core/examples/commands.pel)
calls it first and looks up every name it does not know in
[strings](../../core/examples/strings.pel) and [keys](../../core/examples/keys.pel).
`session_serve` in [session](../../core/examples/session.pel) adds the transactions. It is
the entry point of `server.c`. **The last four files have no proof.**

`SCAN` walks the buckets of the index. The index only grows by splitting a
bucket into itself and a later one, so a scan ends and returns every key that
stays in the store meanwhile. A key can come twice if the index grows.

The host keeps the queued requests of each client and three numbers. For `EXEC`
it runs the whole queue before it serves anybody else, and all changes go to the
log in one frame. `WATCH` relies on a count of writes. Every command that changes
the store stamps the hash groups of its keys with the number of the write, one of
65536 for each key. `WATCH` also puts the key itself into a table of 4096 places,
and a write stamps it there. `EXEC` stops if the key was written after its `WATCH`,
or if it was there and is gone. So a value that was changed and changed back counts
as changed. If a key has more than 104 bytes, or if later watched keys have taken
its place, only the stamp of the group is left. Then a write to another key of the
group stops an `EXEC` that Redis would run. A write to the key itself always does.
`tests/watch.py` runs an example of every command that writes, watches each of
its words and compares with Redis.
`tests/entered.py` compares the data before and after each command. If the data
changed and the log did not grow, it reports the command. After each sequence a
second server loads the log and must show the same data.

### All or nothing

A command that changes data either does all of it or answers an error and changes nothing.
This holds when memory ends in the middle, and when the process is killed. **It is tested,
not proved.** One part is proved: a refused `SET key value` changes nothing with `noeviction`.

| Commands | How |
| --- | --- |
| `SET`, `APPEND`, `SETRANGE`, `INCR` and all others that write one string | the new value is stored next to the old one, then it takes its place |
| `MSET`, `MSETNX`, `MSETEX` | room for all values comes first |
| sets with `SMOVE`, hashes, lists, sorted sets, also with many elements | get the memory, write the entry of the log, change the data |
| streams and groups, `XREADGROUP`, `XCLAIM`, `XAUTOCLAIM` | the same, with one entry for all streams and messages |
| `SUNIONSTORE`, `ZUNIONSTORE`, `ZRANGESTORE`, `GEOSEARCHSTORE`, `SORT` with `STORE`, `COPY`, `RENAME` | the new key is prepared aside and replaces the old one after the entry |
| `RESTORE` | the same, but with several entries, which lie in one frame of the log |
| `DEL`, `LPOP`, `SREM`, `XACK` and all others that only take away | they need no memory for the data |

What is outside:

- **Eviction.** With `allkeys-lru` a refused command may have dropped other keys to make room.
- **`EXEC` and scripts.** Each command in them is all or nothing. If one is refused, those
  before it stay, as in Redis. After a crash all of them are there or none.
- **One `XREADGROUP` that names a stream twice** is done as two reads. If the second finds no
  memory, the answer holds only the first.
- **The log.** If an entry finds no room in the buffer of the log, the server writes a new log
  before it answers, or ends without an answer.

The rest of this section says how it works.

`SADD`, `SREM` and `SPOP` write their log entry before they change the set. `SADD`
works in three steps. It takes all the memory that it can need: wider buckets, a
block for each long member, the record of a new key. If that fails, it gives the
memory back and answers `OOM`. Then it writes the entry. Then it changes the set and
asks for no memory that it cannot do without. A command that changes nothing writes
no entry. `SPOP` with a count goes in rounds of at most 64 members, each with its
own entry.

The commands that change hashes work in the same three steps. A small hash is changed
in a copy, and the copy replaces it after the entry. In a large hash `HSET` first adds up
how much each bucket grows and makes the buckets wide enough. The entry of a command
with deadlines names the fields that it changes and the absolute time.

Lists and sorted sets do the same in their trees. For `RPUSH`, `LPUSH` and `ZADD` with
many elements, [rows](../../core/examples/rows.pel) first finds the leaf of each new element. A leaf
with enough room is made wide enough. For a leaf that would overflow it computes where
the full leaf will be cut and takes a block for each new leaf, and for each inner node
that this can need. Then comes the entry, then the elements go in. `ZADD` puts the new
place of a member in before it takes the old one out.

Streams and their groups do the same. A read of several streams first finds all messages
and claims, then makes room for the marks of all groups, then writes one entry with
everything. [claims](../../core/examples/claims.pel) holds the marks of one group for this.
`SUNIONSTORE`, `ZRANGESTORE`, `GEOSEARCHSTORE`, `SORT` with `STORE`, `COPY` and the like build
the new key aside, write the entry, and only then replace the old key. `RESTORE` builds
aside too, but with several entries. It makes room for everything first, and nothing is
evicted while it builds, so its own key cannot go in the middle.

This order is tested, not proved: `tests/aside.py` and `tests/refused.py` refuse one
request for memory, or all from one request on, or all large ones. They check the pool
after each refusal and compare with a second store that follows the log.
`tests/steps.py` reads the source: after the entry of a command, no way may lead to a
request for memory. Four functions are exempt, because the data stays right if they get
none: they join or split buckets and leaves, or build the index of a sorted set.

### Time and memory

The clock is a word in the store that the host sets, so the code itself reads
no clock. An expired key is absent at once. `cache_sweep` removes a bounded
number of expired records per call.

Records lie in a circular log. Each write first moves or drops some of the
oldest records, in proportion to its own size, so there is no separate
compaction pause. The index grows by one bucket per new key. When live data
reaches 7/8 of the memory, writes fail with the `OOM` error of Redis. With
`--evict` the server drops old keys that were not read recently instead. A key
and its value share one record of at most 1/64 of the memory.

## Hashes, lists, sets and sorted sets

`serve_more` finds these commands in [containers](../../core/examples/containers.pel).
**Only three small functions of the pool have a proof.** `serve.pel` keeps these
types in its log. `server.c` runs without a pool when it has a log, and answers
these commands with the `OOM` error.

- Hashes: `HSET`, `HSETNX`, `HMSET`, `HGET`, `HMGET`, `HDEL`, `HLEN`, `HEXISTS`,
  `HSTRLEN`, `HGETALL`, `HKEYS`, `HVALS`, `HINCRBY`, `HINCRBYFLOAT`, `HSCAN`,
  `HRANDFIELD`, and for the expiry of single fields `HEXPIRE`, `HPEXPIRE`,
  `HEXPIREAT`, `HPEXPIREAT`, `HTTL`, `HPTTL`, `HEXPIRETIME`, `HPEXPIRETIME`,
  `HPERSIST`, `HGETDEL`, `HGETEX`, `HSETEX`.
- Lists: `LPUSH`, `RPUSH`, `LPUSHX`, `RPUSHX`, `LPOP`, `RPOP`, `LRANGE`, `LINDEX`,
  `LLEN`, `LTRIM`, `LSET`, `LINSERT`, `LREM`, `LPOS`, `LMOVE`, `RPOPLPUSH`, `LMPOP`, and
  the forms that wait: `BLPOP`, `BRPOP`, `BLMOVE`, `BRPOPLPUSH`, `BLMPOP`.
- Sets: `SADD`, `SREM`, `SCARD`, `SMEMBERS`, `SISMEMBER`, `SMISMEMBER`, `SPOP`,
  `SRANDMEMBER`, `SMOVE`, `SINTER`, `SUNION`, `SDIFF`, their `STORE` forms,
  `SINTERCARD`, `SSCAN`.
- Sorted sets: `ZADD`, `ZINCRBY`, `ZREM`, `ZSCORE`, `ZMSCORE`, `ZCARD`, `ZCOUNT`,
  `ZLEXCOUNT`, `ZRANK`, `ZREVRANK`, `ZRANGE`, `ZRANGESTORE`, the older range
  commands, `ZREMRANGEBYRANK`, `ZREMRANGEBYSCORE`, `ZREMRANGEBYLEX`, `ZPOPMIN`,
  `ZPOPMAX`, `ZMPOP`, `ZRANDMEMBER`, `ZSCAN`, `ZUNION`, `ZINTER`, `ZDIFF`, their
  `STORE` forms, `ZINTERCARD`, and the forms that wait: `BZPOPMIN`, `BZPOPMAX`,
  `BZMPOP`.

A command that has to wait changes nothing. `session_serve` returns `(0, 0)` with
`x[3] = 5` and the time in milliseconds in `x[4]` (0 means forever). The host
keeps the request and repeats it when the word at `t[POOL] + 1032` has changed,
which happens when a list, sorted set or stream appears or a stream gets an entry.
The client that has waited longest comes first. Before each repetition the host
writes the value of that word at the start of the round into `x[4]`. When
`XREADGROUP` with `CLAIM` waits, `x[8]` is the earliest time at which such commands
should be repeated as well. The host sets it back to 0 then. A list that
another waiting client filled in this round is then left for the next round, as in
Redis. When the time is over, the host sets `x[0] = 6` and calls
once more for the reply. Inside `MULTI`, and through `serve_more`, these commands
answer at once. `server.c` and `serve.pel` do this. `cache.py` lets six clients wait in random
order on this server and on Redis and compares who gets what.

A hash whose fields and values take at most 128 bytes lies in the record of its key:
a byte with the number of fields, then each field and value with its length. If that
would make 8 bytes, a zero byte follows and the first byte has its highest bit set.
A command copies the hash to a fixed place at the start of the pool, works on it
there like on a table, and writes it back. A hash that grows beyond 128 bytes moves
to the pool and stays there. `small_right` states the conditions.

A hash gets room for deadlines when its first field gets one: it moves to the pool,
and each field takes 8 bytes more. Its root holds a time that no deadline of its
fields comes before. A tree in the pool, the agenda, orders these hashes by that time.
Every command first removes the due fields of a few hashes, and a command on a hash
removes the due fields of that hash before it reads. The log keeps deadlines as
absolute times, and it notes each removal with its time, so a restart removes the same
fields. `slots_later` and `agenda_whole` in [kinds](../../core/examples/kinds.pel) state the
conditions. [hash_time](../../core/examples/hash_time.pel) has the commands.
**Nothing of this is proven.**

The record of every other such key holds an 8-byte reference to a root in the
[pool](../../core/examples/pool.pel), the last part of `m` from `t[POOL]` on. `kinds_open`
prepares it. The elements lie in blocks of the pool:

- A hash or set is a [table](../../core/examples/table.pel) of buckets. A bucket is one
  block that packs about 16 elements. The table grows and shrinks by one bucket
  at a time.
- A list is a [tree](../../core/examples/row.pel) whose leaves pack elements up to about
  1 KB. Inner nodes count the elements below them, so any index takes one walk
  down.
- A sorted set is a tree ordered by score, then member. With more than one leaf
  it also has a table from member to score.
- Elements above 512 bytes have a block of their own.

Scores are doubles. [real](../../core/examples/real.pel) adds them with integer
instructions, and `test_real` compares it with the processor on ten million
pairs.

Other small values are one block and large ones many blocks of the same kind, so no
command converts them. A root is alive as long as a record refers to it.
`DEL`, `SET`, expiry and eviction only end the record. Later commands that
create a container look at a few roots and free those without a record.

A command makes room first and then opens its keys. `kinds_ready`, `record_room` and
`cache_room` can drop any key, also one that this command uses. A command that must
look at a key to know its need opens it again afterwards, and the key may be gone.
So between the last time that a command makes room and its end, nothing is dropped:
`t[EVICTED]` does not change when `record_store` writes a record. Only a build with `HARSH` checks this. Nobody has
proved it. Commands on strings may drop keys when they store, but the log has their
value and not the command. `RESTORE` and scripts run several commands, and the rule holds for each.

The conditions that each command must keep are `spec fn` next to the code:
`pool_whole` in [pool](../../core/examples/pool.pel), `table_whole` in
[table](../../core/examples/table.pel), `row_whole` and `row_ordered` in
[row](../../core/examples/row.pel), and `kinds_whole`, `record_right` and `records_differ` in
[kinds](../../core/examples/kinds.pel). `owned` counts references: each block in use has
exactly one, and no reference leads anywhere else. A root without a record is
allowed until it is freed. This costs memory for a while, but is not an error.
Three functions of the pool are proved: `pool_class`, `pool_link` and
`pool_unlink` set the links of a free list as stated and change no other byte.
[conditions.py](../../core/tests/conditions.py) evaluates the text of these functions on the
memory of a running store. It also damages the memory and compares the verdict
with `kinds_right`.

`kinds_right` checks the whole structure while the program runs: blocks follow
each other without a gap, free neighbours are joined, every used block has
exactly one owner, counts are exact, an element is in the bucket of its hash and
only once, and every record has its own root. `test_blocks` compares the pool,
the table and the tree with plain arrays, and finds six faults put in on
purpose. `test_containers` sends random commands to this code and to
redis-server and compares every reply, errors included. It also fills small
stores with eviction and expiry, repeats every log entry on a second store and
compares all keys.
A second build has `HARSH` in [pool](../../core/examples/pool.pel) set to 7. There one of eight
calls that make room drops every key, and freed blocks are overwritten.

Processor time per command with 100 commands per read, one million commands on
one million names, Apple M-series, redis-server 8.6.0:

| Command | Pel | Redis | Memory, Pel | Memory, Redis |
| --- | --- | --- | --- | --- |
| `HSET`, one large hash | 570 ns | 870 ns | 21 MB | 40 MB |
| `HGET`, one large hash | 480 ns | 650 ns | | |
| `HSET`, many hashes with one field | 630 ns | 810 ns | 46 MB | 70 MB |
| `HGET`, many hashes with one field | 480 ns | 490 ns | | |
| `SADD`, one large set | 460 ns | 710 ns | 12 MB | 21 MB |
| `ZADD`, one large sorted set | 1480 ns | 2140 ns | 39 MB | 47 MB |
| `ZSCORE` | 530 ns | 630 ns | | |
| `ZRANK` | 810 ns | 1400 ns | | |
| `ZRANGE` of 10 elements | 630 ns | 790 ns | | |
| `ZINCRBY` | 1950 ns | 2410 ns | | |
| `RPUSH`, one list | 270 ns | 460 ns | 11.4 MB | 12.4 MB |
| `LINDEX` in the middle | 310 ns | 1460 ns | | |
| `LRANGE` of 10 elements | 500 ns | 1800 ns | | |
| `LPOP` | 320 ns | 550 ns | | |

A hash with one field of 5 and 10 bytes takes 70 bytes, in Redis 98. With five
short fields it is 112 against 146, with ten 160 against 198.

With a deadline on one of five short fields a hash takes 340 bytes, in Redis 267. Such
a hash has left the small form. `HEXPIRE` takes 2050 ns against 2400 there, `HTTL`
700 against 950, `HSETEX` 1150 against 2100, and `HGET` 500 against 700.

To change all fields or none has a price. Instructions per command, before and now, in
hashes of 500 fields for 100 fields and of 5000 for one:

| Command | Before | Now | Change |
| --- | --- | --- | --- |
| `HSET`, 100 values that change their length | 185219 | 219508 | +19 % |
| `HPEXPIREAT`, 100 fields | 219972 | 236183 | +7 % |
| `HGETEX` with a deadline, 100 fields | 292081 | 308746 | +6 % |
| `HSET`, one value that changes its length | 4883 | 5091 | +4 % |
| `HSET`, 100 new fields | 264239 | 273467 | +3 % |
| `HSET`, one new field | 5929 | 6052 | +2 % |
| `HSET`, 100 values of the same length | 146113 | 146750 | +0.4 % |
| `HSET`, 100 fields of a hash with deadlines | 209411 | 164437 | -21 % |
| `HSETEX`, 100 fields | 410710 | 297396 | -28 % |

The machine was busy, so single numbers vary by about a third.

Differences from Redis:

- `LSET` refuses an index above 32 bits. Redis cuts it to 32 bits.
- The order of `HGETALL`, `SMEMBERS` and scans differs, and a scan returns whole
  buckets.
- A score of `-0` is stored as `0`. Redis shows `-0` in the reply of `ZADD INCR`
  and `ZINCRBY`.
- Scores are always written as the shortest text that reads back the same.
  Redis writes up to 17 digits in some replies.
- A field of a hash is gone at its deadline. Redis keeps it until its cleaner comes, and
  until then `HLEN` and `HDEL` count it and `HEXPIRE` brings it back.
- `HINCRBYFLOAT` adds decimal numbers exactly. Redis adds binary numbers, so its
  last digits can differ.
- A radius of 0 finds the member it starts from. Redis finds it on macOS but not
  on Linux for Arm, where its own rounding moves the member by up to 3 nm.
- Ranges by `LEX` need equal scores. With different scores the result is undefined
  in Redis, and it differs here.
- `OBJECT IDLETIME` is always 0.
- `DEBUG quicklist-packed-threshold` is accepted and changes nothing.
- `DEBUG RELOAD` takes no options. It sends every value through `DUMP` and `RESTORE`
  in place and writes no file.
- `DEBUG` cannot be used inside `MULTI`.
- The memory limit counts records, elements and 4 KiB for the server itself.
- `ZUNION` and `ZINTER` add the scores of more than 64 keys in the given order.
  Redis starts with the smallest key, so the last digit can differ.
- `OBJECT ENCODING` follows the present size. Redis keeps the large form when a
  key shrinks again.
- A full pool answers the `OOM` error, or drops keys of containers if eviction is
  on. What a refused command leaves is under "All or nothing".
- The pool does not move blocks. It uses at most 16 GiB, because the size of a free
  block has 30 bits. More memory than that stays unused.

## Streams

[stream](../../core/examples/stream.pel) has `XADD`, `XLEN`, `XRANGE`, `XREVRANGE`, `XDEL`,
`XTRIM`, `XSETID` and `XCFGSET` with their options. [group](../../core/examples/group.pel) has `XREAD`,
`XREADGROUP`, `XGROUP`, `XACK`, `XPENDING`, `XCLAIM`, `XAUTOCLAIM`, `XACKDEL`,
`XDELEX` and `XINFO`. **Nothing in them is proven.** [entries](../../core/examples/entries.pel)
and [peers](../../core/examples/peers.pel) hold the layout and its conditions as specification
functions (`stream_whole`, `group_right`). `kinds_right` checks them while the
program runs, and `conditions.py` compares both after random damage.

A stream is a tree of blocks with many entries, in the order of their IDs. The time
part of an ID is the key of the tree, so an ID is found like a score in a sorted
set. A stream keeps up to 15 different lists of field names. An entry with a known
list stores only its values.

A group keeps its pending entries in a tree by ID, each with the time, the number of
deliveries and the consumer. Each consumer keeps a second tree with only its own
IDs, so reading its history or removing it does not look at the entries of others.

`XADD` with `IDMP` or `IDMPAUTO` adds an entry once, however often a producer sends it.
[ledger](../../core/examples/ledger.pel) remembers for each producer the IDs it sent: a table from
its ID to the ID of the entry, and a tree by the ID of the entry, from which the oldest
go first. The log keeps this table, also after a rewrite, so a repeated request is
found after a restart. `ledger_whole` states the conditions.

`test_containers` compares random commands with redis-server, `test_cache` clients
that wait, and `durable.py` the state after a restart.

Measured beside Redis 8.6.0 with a million entries, processor time of the server,
through one connection with 1000 commands at a time, on a busy machine:

| Command | Pel | Redis |
| --- | ---: | ---: |
| `XADD`, one short field | 640 ns | 1000 ns |
| `XRANGE` of one ID | 2000 ns | 3600 ns |
| `XRANGE` with `COUNT 10` | 2800 ns | 6300 ns |
| `XREAD` of the last entry | 1400 ns | 5800 ns |
| `XDEL` | 1500 ns | 3700 ns |
| `XREADGROUP` with `COUNT 1` | 3800 ns | 6500 ns |
| `XACK` | 2600 ns | 3600 ns |
| `XCLAIM` with `JUSTID` | 2900 ns | 4400 ns |
| `XADD` with `IDMP`, one producer | 1550 ns | 1550 ns |
| `XADD` with `IDMP`, 1000 producers | 3500 ns | 1800 ns |
| Bytes for each ID kept, 1000 producers | 31 | 113 |
| Bytes per entry: one short field | 18.9 | 17.4 |
| Bytes per entry: three short fields | 36.4 | 41.7 |
| Bytes per entry: one field of 200 bytes | 224 | 220 |
| Bytes per pending entry | 43 | 323 |

Differences from Redis:

- `COPY` leaves out what `XADD` with `IDMP` has remembered, as in Redis.
- `CONFIG` has no `stream-idmp-duration` and `stream-idmp-maxsize`. The start values
  are 100 seconds and 100 IDs.
- `XREADGROUP` with `CLAIM` and `BLOCK` wakes up when a pending entry becomes old
  enough. If another client makes the entry older with `XCLAIM` and `IDLE` or `TIME`,
  it can notice that late.
- `XREADGROUP` with `CLAIM` returns entries that were delivered in the same
  millisecond in the order of their IDs. Redis returns them in the order of delivery.
- A client that waits in `XREADGROUP` for a key that expires gets the error with the
  next command that changes something.
- A client that waits in `XREAD` with `$` for a key that is deleted, and then
  replaced by another stream with smaller IDs, gets the entries of that stream.
- A client waits for a key, another client gives the key a value of another type, and
  `SORT` with `STORE`, `ZUNIONSTORE`, `GEOSEARCHSTORE` or a similar command replaces it
  by a list or sorted set. The waiting client gets its element. In Redis it goes on
  waiting although the element is there.
- `XINFO STREAM` counts nodes as if each held 100 entries.
- Trimming with `~` removes whole hundreds of entries, or all of them. Redis
  removes whole nodes, whose size also depends on the bytes, so the number of
  removed entries can differ.
- `LPOP` and `RPOP` with a count and `LMPOP` are logged as `LTRIM`, `ZPOPMIN`,
  `ZPOPMAX` and `ZMPOP` as `ZREMRANGEBYRANK`, so a load needs no room for the elements.
- `XADD` with an ID that the server chose, or with trimming, is logged with the
  final ID, and trimming as its own `XTRIM` with the exact length.
- Reading the own history with `XREADGROUP` raises the number of deliveries, as in
  Redis. Here the log keeps it, as one entry with the first and the last ID, so a restart
  does not lower the number. Redis does not log it and does not count it in
  `rdb_changes_since_last_save`.

## Limits of the string commands

Differences from Redis:

- Inline commands accept quotes only around a whole argument and no escapes.
  A NUL byte ends the arguments of the line. Redis 8.6.0 stops answering when a
  NUL byte comes before the line feed.
- Every line of a `*` request and every bulk string must end in CRLF. Redis does
  not look at the byte after CR, or at the two bytes after a string.
- A request has at most 1048576 arguments. Redis allows 2147483647.
- There is one database. `SELECT 0` works. `MOVE` and `SWAPDB` do not exist.
  After a `SELECT` with another number the connection is blocked: it serves only `SELECT`,
  `PING`, `INFO`, `AUTH`, `HELLO`, `RESET` and `QUIT`, and every other command gets an error, until
  `SELECT 0` or `RESET`. This differs from Redis on purpose. A client that ignores the
  error of `SELECT` goes on in database 0, which would mix the data of two databases or
  empty the wrong one. In `MULTI` such a `SELECT` is refused at once and
  `EXEC` runs nothing. A script that catches the error can call nothing but `SELECT` and
  `PING` until it selects 0; its connection is not blocked.
- `INCRBYFLOAT` calculates in decimal and rounds to 17 digits after the point, a
  tie to the even digit, so 1 plus 0.1 is 1.1. Redis uses the `long double` of its machine. Hexadecimal
  numbers are an error, and a value has less than 310 digits before the point.
- `SETRANGE`, `SETBIT` and the like write the whole value again.
- `OBJECT ENCODING` says what Redis uses for a new key with the same content.
  Redis keeps the larger form when a value shrinks. `OBJECT IDLETIME` is always 0.
- [geo](../../core/examples/geo.pel) computes sine, cosine and arcsine with whole numbers. A
  distance can differ from Redis in the last digits of a 64 bit number, so in the
  fourth digit after the point now and then. Members at equal distances can come
  in another order.
- `DUMP` writes the plain forms of version 9 of the RDB format, without
  compression, and streams as type 21, which Redis reads since 7.2, or as type 26
  after `XADD` with `IDMP`. `RESTORE` reads the forms that Redis 8.6.0 writes, and
  streams of types 15, 19, 21 and 26. It checks `IDLETIME` and `FREQ` and ignores
  them.
- The sparse form of a HyperLogLog has at most 3,000 bytes.
  `hll-sparse-max-bytes` cannot be set. `PFSELFTEST` is missing, and
  `PFDEBUG SIMD` always answers `disabled`.
- In a script, Redis sorts a set for `SORT` with `BY nosort`. `serve` keeps its own
  order there.
- `SORT` with `ALPHA` compares whole elements by their bytes. Redis stops at a
  NUL byte and uses the order of the locale.
- `BITFIELD` with `OVERFLOW SAT` and a number near -2^63 stores the smallest value
  of the field. Redis stores the largest one, because its own check overflows.

[server.c](../../core/examples/server.c) is the socket host. It listens on the loopback
interface and has no authentication. [cache.c](../../core/tests/cache.c) compares the
store with a model under a simulated clock, and [cache.py](../../core/tests/cache.py)
compares every reply with a local `redis-server`.

## Surviving a crash

[log](../../core/examples/log.pel) and [restore](../../core/examples/restore.pel) keep the store on
disk. Pel code builds and checks every byte of the file. The host in
[durable.h](../../core/examples/durable.h) moves bytes, calls the system and reads the
length of a frame when it copies one to a new file.

The host relies on these assumptions about the file system, and on no others:

1. A write that is not synced yet can be lost in any part. After a crash each
   byte it covers holds the old or the new value, in any mixture and any order.
2. Bytes past the end of the last synced file can hold anything. The length can
   be any value between the lengths before and after the unsynced calls.
3. A successful sync makes the bytes and the length of the file durable. On
   macOS this is `fcntl(F_FULLFSYNC)`, because `fsync` there leaves the data in
   the cache of the drive. On Linux it is `fsync` for a new file and `fdatasync`
   for an append, which also makes the new length durable.
4. `rename` is atomic. After a crash the name leads to the old or the new file.
   A sync of the directory makes the new name durable.
5. Synced bytes do not change on their own, and the drive does not lie about a
   sync. After a failed sync nothing is known about the bytes it covered.
6. If only the process dies, the system still completes its writes or keeps
   them in memory for the next process.

The claim is: after a crash the recovered state equals the state after some
prefix of the commands, and the prefix contains every command whose reply
was sent. A command with several keys is in the prefix as a whole.

A log file has a 32 byte header and a sequence of frames. Integers are
little-endian 64-bit words.

| Part | Fields |
| --- | --- |
| header | `PELLOG2\n`, generation, length of the part that was synced before the file got its name, check |
| frame | length of the entries, sequence number, time in ms, entries, zeros up to a multiple of 8, check |
| entry | kind (1 byte), key length (4), value length (4), deadline (8), key, value |

Files that start with `PELLOG1\n` have the same form and are still read. A
program that meets an unknown version or an unknown kind of entry stops with an
error.

| Kind | Meaning |
| --- | --- |
| 1 | put a string |
| 2 | drop a key |
| 3 | new deadline of a key, 0 for none |
| 4 | clear everything |
| 5 | repeat the request in the value, or several requests one after the other, for types other than strings |

Hashes, lists, sets, sorted sets and streams use kind 5. The server without a C host
replays it. The C host refuses it, so it has no such types when it writes a log.

An entry of kind 1 to 4 describes a change of the state, not a command. The functions of the cache write it when they make the
change, so a command cannot forget it. A key that expires or that `--evict`
drops gets an entry too, and so it does not come back after a restart. The check of a frame covers all its words and starts from the
check of the frame before it. The first one starts from the generation, so an old
frame that shows up in a reused block does not continue the log.

One frame holds the changes of all requests that the host read in one round. The
host writes it, syncs once and then sends the replies. If a write or a sync
fails, the process stops without a reply.

For the server without a C host, [serve](../../core/examples/serve.pel), the order is
tested, not proved. On Linux, [order](../../core/tests/order.c) follows its system calls: no
reply to a `SET` leaves before its entry is written, and with
`appendfsync always` none before the sync. The parts below it are proved.
`log_put` leaves no entry waiting when it succeeds, and `sync_bytes` and
`log_swap` leave no write that is not synced. A small program made of them
answers only after the sync, also when the log changes to a new file.

`save` of the server is proved: when it succeeds and there is a log, no entry
waits, and with `appendfsync always` nothing is left to sync. `send_ready`, which
sends the replies of a round, asks for just this. That `cycle` calls the two in
this order is tested, not proved. While a script runs, `busy_round` also sends
replies. It must skip a client whose reply waits for that round, which bit 2 in
`F_LISTED` marks and `released` checks. This is tested too, not proved.

Recovery reads the header, takes the longest prefix of valid frames, applies
it and cuts the file there. Nothing expires while the log is applied, because
every removal has its own entry. The cache then goes on from the last recorded
time. It then writes the last frame
again and syncs the file and the directory before it answers any request. The
second write matters after a failed sync: the cache can hold a frame that the
disk does not have. A file whose prefix ends before the length in the header is
damaged, and the host refuses to start.

The Pel server keeps what it cuts. It first copies the part after the last valid
frame to a new file, `NAME.cut-1`, and prints one line with the place, the bytes, the
number of whole commands in the part, or "at least" a number if counting takes too
long, and the name of the file. A power cut can leave such
commands behind a gap, and so can a fault of the disk. If the copy fails, the
server does not start.

A frame can be valid and still hold a command that answers an error when it is
repeated. Then the server does not start. It prints the byte, the command, the key and
the answer. Two options help. They need `--appendonly yes`,
and the server ends after each of them:

- `--log-check yes` reads the whole log, prints each refused command, at most 100, and
  the counts, and changes nothing on the disk. The status is 1 if something is wrong.
- `--log-repair skip` leaves out the refused commands. `--log-repair cut` ends the log
  before the first one. Both first copy the old file to `NAME.before-1`. Later commands can depend
  on one that was left out. The count of later commands with the same first
  key gives a hint, no more. Both also mend a log whose synced part is damaged; a normal
  start refuses such a file.

If memory is too small for a command, the server says so. It never leaves out a command for that reason.
A rewrite of the log prints the same line once if it meets a refused command.

To shorten the log, a child process of the C host writes the live entries to a
new file and syncs it. The parent goes on with the old file, then copies the frames written in
the meantime, syncs the new file, renames it and syncs the directory. A crash
before the rename leaves the old file in place. A crash after it finds a
complete new file.

[rewrite](../../core/examples/rewrite.pel) does the same without a second process. The
synced part of the old file does not change any more, so it stands for a state.
The program applies it to a second, empty store, writes that store to the new
file, and then copies the frames written in the meantime. The server
answers requests between the steps. A step does about 1 MiB of work and four
times the bytes that the last round added to the log, so the rewrite always
catches up. The live store
is not read, so no change can be seen half. The price is address space for a
second store. Its memory is used only once a rewrite runs. If the second store
or the disk is too small, the program gives up and keeps the old file.

These functions have proofs about the machine code:

- `log_note` appends one entry and leaves the earlier ones alone.
- `log_seal` turns the waiting entries into a valid frame.
- `log_scan` returns the longest prefix of valid frames.
- `log_survives` states the link to the assumptions: if two files agree on the
  synced bytes, every frame that is valid in the first is valid in the second at
  the same place. With `log_scan`, recovery finds every synced frame.
- `log_open`, `log_head` and `log_last` write the header, read it and find
  the last frame.

`log_replay` and `log_dump` have no proof yet, and neither has the
store below them. That the recovered table equals the state
of the prefix is tested, not proven. The host is C and is tested only.

The check is a 64-bit hash without a key. It is not a proof against every
corruption. A torn frame that happens to have the right check would be accepted.
For random damage the chance is about one in 2^64. Someone who can write
to the file can forge it.

[A test](../../core/tests/durable.c) runs the same host code on a simulated disk. It stops
a random run at every write, sync, rename and cut, builds the file from
arbitrary parts of the unsynced writes, recovers and compares every key, value
and deadline with the states before the crash. It also evicts keys, lets them
expire, turns the clock back, stops the process alone, fails syncs and crashes
again during recovery. It does not crash the two processes of a rewrite at
separate points.
[Another test](../../core/tests/durable.py) kills the real server under load. No test cuts
the power of a real machine.

```sh
server --port 6380 --log data/store.log --rewrite 64
```

`--rewrite` sets the size in MiB below which the log is never rewritten. Above
it, the host rewrites a log that has doubled.

The time of the cache never goes back while the server runs, even if the clock
of the machine does. After a restart it is at least the time of the last
recorded change. A clock that went back can therefore make a remaining time to
live longer, but a key that a client saw expire stays away.

[serve](../../core/examples/serve.pel) is the cache server without a C host. It uses
`session_serve`, the same log format, and `epoll` or `kqueue`:

```sh
pel build core/examples/serve.pel serve --out serve \
  --room table=1073741824 --room memory=17179869184 --room area=17179869184
./serve --port 6380 --appendonly yes --appendfilename cache.log
./serve cache.conf --maxmemory 512mb --maxmemory-policy allkeys-lru
```

Settings have the names and the units of Redis. They come from a file, whose
path is the first argument, and from arguments, which win over the file:

| Setting | Default | `CONFIG SET` |
| --- | --- | --- |
| `port`, `bind` (one IPv4 address) | 6379, 127.0.0.1 | no |
| `maxclients` | 10,000, less if `area` is small | yes, up to the number at the start |
| `timeout` in seconds | 0, never | yes |
| `requirepass` | none | yes |
| `maxmemory` | 0, what the rooms hold | yes, up to the value at the start or the rooms |
| `maxmemory-policy`: `noeviction` or `allkeys-lru` | `noeviction` | yes |
| `appendonly` | `no` | yes, not inside a transaction |
| `appendfilename` | `appendonly.pel` | no |
| `appendfsync`: `always`, `everysec` or `no` | `always` | yes |
| `auto-aof-rewrite-min-size`, `auto-aof-rewrite-percentage` | 64 MiB, 100 | yes |

If the log needs more room than `maxmemory` gives when the server starts, it loads
the log again with a store of twice the size, and says so. The limit for clients
stays the same: with `noeviction` they may read `-OOM` until there is room. A log
that does not fit into the memory of the server ends it and stays unchanged.
While it loads, the elements of hashes, lists, sets, sorted sets and streams may take
three and a half ninths of `memory` instead of two, because the same commands can
need more room when they are repeated. Clients keep to two ninths.
So a log that the server has written and confirmed loads again on the same machine
with the same settings. This is tested, not proved: servers of 8 MB that were filled
until they refused or evicted, with each of these types and with keys and fields that
expire, killed, started again and compared. With `maxmemory` full and
eviction allowed, the server may evict a few keys directly after the start.

A log written by this version may hold entries that an older version cannot load. Keep a
copy of the log from before the update if you may want to go back.

Logs from versions before 24 December 2026 can hold a hash field without the deadline
that `HSETEX` gave it, if the memory ran out at that moment. After a start the field is
there and stays, and nothing marks it.

New log entries wait in a buffer until they are written, at least a ninth of the memory. If the
entries of one command or transaction do not fit, the server writes a new log of all
data before it answers.
`maxmemory` counts the data in the store. When a new limit is lower, the server
drops old keys step by step, or refuses commands that need memory.

The limits that choose the encoding of a type in Redis, such as
`hash-max-listpack-entries`, `list-max-listpack-size` or
`stream-node-max-bytes`, and their older `ziplist` names are accepted, checked
and returned. **They have no effect:** this server has one form for each type,
and `OBJECT ENCODING` answers with the default limits.

`save` and `databases` exist with one possible value each. Without
`requirepass` everybody who reaches the port can use the server.

**TLS.** `tls-port` opens a second port on which the server speaks TLS 1.3 and nothing
else. **Do not protect real data with it: nobody has reviewed this code for use in
production, and nothing in it is proven.** The limits of [the library](crypto.md#a-server-for-tls-13)
hold: one suite, X25519, Ed25519 certificates.

```sh
openssl req -x509 -newkey ed25519 -nodes -keyout key.pem -out cert.pem -days 30 \
    -subj /CN=localhost -addext subjectAltName=DNS:localhost
./serve --port 0 --tls-port 6380 --tls-cert-file cert.pem --tls-key-file key.pem \
    --tls-auth-clients no
redis-cli --tls --cacert cert.pem -p 6380
```

- `port 0` closes the open port. Both ports can be used at the same time.
- `tls-cert-file` holds the certificate of the server and then those above it, in PEM,
  together up to 8,000 bytes. `tls-key-file` holds the Ed25519 key without a password.
  The server does not start if the first certificate is for another key.
- The server cannot check certificates of clients. Redis asks for them unless
  `tls-auth-clients no` is set, so this server refuses to start without that line.
- The four settings cannot be changed while the server runs, and other `tls-` settings
  do not exist. A new certificate needs a new start.
- Each connection takes 64 new random bytes from the system. A reply is encrypted only
  after the log holds its command.
- A connection takes up to 76 KiB more, and only with `tls-port` is this room kept.
- A client that stops in the middle of the handshake keeps its place until it leaves or
  `timeout` ends it.

Processor cycles of the server for each command, 50 clients, Apple M4 Pro on a very busy
machine, best of 4 runs:

| Command | `serve` | `serve`, TLS | Redis 8.6.0 | Redis, TLS |
| --- | ---: | ---: | ---: | ---: |
| `SET`, 3 bytes, 16 at once | 1,345 | 2,045 | 2,836 | 3,222 |
| `GET`, 3 bytes, one by one | 21,004 | 27,650 | 22,156 | 26,607 |
| `SET`, 4 KiB, one by one | 23,127 | **52,687** | 22,611 | 31,057 |
| `GET`, 4 KiB, one by one | 22,866 | **57,841** | 22,935 | 30,288 |

Long values are slow over TLS, because the cipher works without vector instructions.
OpenSSL chooses its own cipher here. The open port needs as many instructions as before.

[pem](../../core/examples/pem.pel) reads the files and [veil](../../core/examples/veil.pel) lies between the
socket and the buffers of a client.

The host itself answers PUBLISH, SUBSCRIBE, UNSUBSCRIBE, PSUBSCRIBE,
PUNSUBSCRIBE, PUBSUB, AUTH, HELLO, INFO, CLIENT, CONFIG, TIME, ROLE, RESET,
BGREWRITEAOF, SHUTDOWN, SLOWLOG, MONITOR, EVAL, EVALSHA and SCRIPT. These points
differ from Redis:

- `appendfsync` is `always` unless it is set. Redis uses `everysec`.
- `HELLO 3` selects RESP3. [resp3](../../core/examples/resp3.pel) turns each finished RESP2
  reply into its RESP3 form: maps, sets, doubles, null and push messages. It has
  no proof. Clients that stay on RESP2 do not run it. There are no attributes, big
  numbers or client side caching.
- Scripts: see [below](#scripts-in-the-cache-server). No ACL.
- `CLIENT` knows ID, INFO, LIST, KILL, PAUSE, UNPAUSE, REPLY, UNBLOCK, SETNAME,
  GETNAME, SETINFO, NO-EVICT, NO-TOUCH, GETREDIR and HELP. There is one user, `default`.
  A name has at most 512 bytes; Redis has no limit. `CLIENT KILL LADDR` compares with the address of `bind`. NO-TOUCH has no effect.
- While `CLIENT PAUSE` holds writes, a read still removes a key whose time is over.
- SLOWLOG times single commands. If `slowlog-log-slower-than` is 5000 or more, up to 256
  short commands such as GET and SET are measured together with the next longer one, so
  a time can be too high by about the time of these. It keeps at most 1,024 entries in 1 MiB.
- MONITOR shows no commands that scripts send.
- `INFO commandstats` and `INFO errorstats` count calls, refused and failed
  commands and errors like Redis, also inside transactions and scripts. The time
  of a command is not measured: `usec` is always 0. `INFO` alone leaves
  `commandstats` out, as in Redis. `KEYSIZES` and `latencystats` are missing.
- After a restart from the log the `idle` time of consumers in `XINFO` is not exact, and a
  consumer without pending messages may show no last activity.
- `SMOVE` of a member that the target already has counts as a change of the target
  for WATCH, so EXEC may answer null where Redis runs the transaction.
- `SORT`, `ZUNIONSTORE` and the like wake a waiting client if they replace a key of
  another type by the type it waits for. Redis wakes it at the next change.
- After a script that fills more than 48 different keys for which clients wait, these clients may
  be served in the order in which they began to wait. Redis goes by the order in which the keys
  were filled.
- `CONFIG SET appendonly yes` writes all data to a new log, which replaces the
  file of that name. The server answers nobody meanwhile: 0.2 seconds for
  800,000 small keys. Redis writes in a child process.
- One text value may have 1/576 of `memory`.
- A ninth of `memory` holds records and two ninths hold the elements
  of hashes, lists, sets, sorted sets and streams. The rest is for the entries of one
  round and for the second store and the buffers of a rewrite, which also need half
  of `table`. The room for the log is kept when the log is off. A room is address
  space. It takes memory only where it was used.
- It reads the log in parts, so the log may be larger than every room.
- It waits up to five seconds if another process holds the lock of the log.
- Each client has two buffers of 64 KiB. For longer requests and replies it
  borrows large buffers, 1/42 of `area` each. Eight clients can do so at a time,
  others wait. While others wait, a client that reads nothing for a minute loses
  its connection, and so does a client whose messages fill its buffer.
- If macOS has no network buffers left, `send` fails, and nobody knows how many
  bytes went out before. So the client loses its connection. A second try could
  send bytes twice.
- EXEC starts only when a large buffer is free. Longer replies wait in the free large
  buffers, twice 1/42 of `area` in each. If these are not enough, the transaction runs
  completely and the client loses its connection. A message for a client that still has
  to receive such replies also ends its connection.
- EXEC runs a queue that was accepted before the memory limit was reached. Redis
  refuses it.
- The queue of a transaction may have 192 KiB, and for four clients at a time the
  size of a large buffer. Longer ones are refused before they run. The names a
  client subscribes to may have 64 KiB.
- The server rewrites the log in steps between requests, not in a child process.

Time in the cache never goes back. If the wall clock is set back, the monotonic
clock continues it.

### Scripts in the cache server

`EVAL`, `EVALSHA`, their `_RO` forms and `SCRIPT LOAD | EXISTS | FLUSH | KILL` run Lua 5.1.
[lua_compile](../../core/examples/lua_compile.pel) turns the text into instructions,
[script](../../core/examples/script.pel) runs them, [lua_run](../../core/examples/lua_run.pel) holds the
values, [lua_match](../../core/examples/lua_match.pel) patterns and `string.format`,
[lua_codec](../../core/examples/lua_codec.pel) `cjson`, `cmsgpack` and `bit`, and
[number](../../core/examples/number.pel) the arithmetic, which uses integers only.
None of these files has a proof, not even for memory safety.

- Closures, varargs, `pcall`, `error`, all loops, `s:len()`, `redis.call`,
  `redis.pcall`, `redis.sha1hex`, `redis.error_reply` and `redis.status_reply` work,
  most of `math` and `table`, all of `string` but `dump`, `cjson.encode` and `decode`,
  `cmsgpack.pack`, `unpack`, `unpack_one` and `unpack_limit`, and `bit`.
- Not supported yet: `struct`, metatables, `os.clock`, `loadstring`, `redis.setresp`,
  the settings of `cjson`. A script that reaches one of them ends with an error.
- `no-writes` in a `#!lua` line is enforced, as in `EVAL_RO`, and `allow-oom` lets a
  script write above `maxmemory`. The other flags are accepted and have no effect.
- **Functions.** `FUNCTION LOAD`, `LIST`, `DELETE`, `FLUSH`, `DUMP`, `RESTORE`, `STATS`,
  `KILL`, `FCALL` and `FCALL_RO` work ([library](../../core/examples/library.pel)). Redis reads the
  dumps of this server and the other way round. Differences: a call begins with the code
  of the library, so its local variables start anew each time, while Redis keeps them.
  A counter `n = n + 1` therefore gives 1 in every call. For a function that writes to
  such a variable, `FUNCTION LOAD` succeeds and the server writes a warning to its error
  output, with the names of the library, the function and the variable (at most 16 KiB of
  warnings while the server runs). A table that serves as a cache starts empty in every
  call; the results stay right, only slower. There is no warning for tables, so a
  counter inside a table is wrong too and not reported. Keep such numbers in keys.
  Loading may use `pcall`, `error` and `math`, which Redis refuses. The libraries have
  4 MB. With a log they are kept in a file of their own, `<appendfilename>.functions`,
  written before the reply to `FUNCTION LOAD`; without a log they are lost at the end.
- **Time.** After `lua-time-limit` (also `busy-reply-threshold`, 5000 ms, 0 for never)
  other clients get `BUSY`, as in Redis. `SCRIPT KILL` stops a script that has written
  nothing, `SHUTDOWN NOSAVE` ends the server without the writes of the script. Pattern
  matching can be stopped as well. `WATCH` waits until the script ends, and so do
  the time-outs of waiting clients.
- `table.sort` is written in Lua and slower than in Redis.
- `cjson.encode` and `cmsgpack.pack` write the fields of a table in an order of their own.
- **Errors.** Writes made before an error of the script stay, as in Redis.
- **Memory.** `script-memory-limit` (64 MB, 8 to 384 MB) bounds what one script may
  allocate. Nothing is freed while a script runs. `INFO memory` shows the largest use
  so far as `script_memory_peak`. An eighth of `area` is address space for scripts.
- Before the first write the server checks `maxmemory` and the room in the store.
  Before each write it checks the room in the log. A script can still end with `OOM`
  after some writes.
- All writes of a script reach the log together or not at all.
- An error message does not name the variable: `attempt to index a nil value`.
- `a % b` rounds twice, as the formula of Lua says. Redis on Arm rounds once, so the
  last digits can differ for fractions and very large numbers.
- In `v ~= f()` or `v + f()`, where `f` changes `v`, the old value of `v` is used. Lua
  leaves the order open. The same holds for `#t` if `t` has holes.
- A reply of a script may have about 1/65 of `area`: 63 MB with 4 GiB.

[A test](../../core/tests/scripts.py) runs random scripts here and in redis-server, compares
replies, data and the commands for functions, and then restarts the server from its log. It also compares what other
clients see during a slow script, and kills the server during one: every confirmed
write is there, nothing of the script. [Another](../../core/tests/script_library.py) compares the
libraries on random patterns, formats, JSON texts and packed values.

A comparison with redis-server 8.6.0 on the same machine, requests per second
with `redis-benchmark`, best of three, without a log. The machine was busy with
other work, so read them as an order of size:

| Clients, pipeline | SET serve | SET redis | GET serve | GET redis |
| --- | --- | --- | --- | --- |
| 1, 1 | 53,191 | 61,100 | 51,458 | 70,755 |
| 50, 1 | 90,539 | 92,764 | 91,827 | 87,374 |
| 500, 1 | 97,276 | 92,081 | 98,717 | 108,401 |
| 50, 16 | 1,048,218 | 672,948 | 956,938 | 849,618 |
| 50, 100 | 4,338,395 | 1,417,434 | 2,202,643 | 1,823,154 |

[A test](../../core/tests/serve.py) compares the replies of the host with redis-server and
tries slow readers, 500 clients, limits, time-outs and the log policies.
[Another](../../core/tests/durable.py) kills the server under load: every confirmed command
is there after a restart. [A storm](../../core/tests/storm.py) sends random commands of all
types from six connections: transactions, waiting clients, RESP3, channels, expiry,
rewrites of the log and kills. It compares each reply and the data after each
restart with redis-server, and shrinks a fault to a short case. With `--crowded` it
fills a small `maxmemory` and compares the server with itself.
[A test](../../core/tests/shelf.c) runs the code that
writes, reads and rewrites the log on the simulated disk and stops it at every
write, sync and rename, with steps of 64 bytes. It compares the state after
recovery with the last states before the crash. **The server has no proof.**
`MSG_NOSIGNAL` needs a recent macOS.

## Data from and to Redis

[rdb_log](../../core/examples/rdb_log.pel) turns an RDB file of redis-server into a log, and
[log_rdb](../../core/examples/log_rdb.pel) turns a log into an RDB file:

```sh
pel build core/examples/rdb_log.pel rdb_log --out rdb_log \
  --room area=4294967296 --room y=4096
pel build core/examples/log_rdb.pel log_rdb --out log_rdb \
  --room table=268435456 --room memory=4294967296 --room area=4294967296
./rdb_log dump.rdb cache.log
./log_rdb cache.log dump.rdb
```

`rdb_log` reads the format of Redis 8.6.0: strings, lists, sets, sorted sets,
hashes, streams, deadlines of keys and of hash fields, and compressed values.
Streams keep their groups, consumers, pending entries and what `XADD` with `IDMP`
has remembered. `log_rdb` needs room for a whole stream in `area`.
`rdb_log` stops with an error at module data, functions and databases other
than 0, and at older encodings that Redis 8.6.0 does not write. `log_rdb`
writes all types, and the deadlines of keys and of hash fields. Both refuse to
replace a file. An RDB
file may take up to half of `area`.

[digits](../../core/examples/digits.pel) writes a double as the shortest text that reads
back as the same number. The scores of sorted sets need it.

None of these programs has a proof. [A test](../../core/tests/rdb.py) fills redis-server
8.6.0 with random data and moves it through both programs. The content must be
equal, and damaged files must be refused.
