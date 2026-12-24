# A key-value store

[probe](../../core/examples/probe.pel) and [insert](../../core/examples/insert.pel) work on an
open-addressing hash table. A `u64` slice holds the keys and values.
Both contracts share one table invariant: no empty slot lies between the
home slot of a key and the slot that holds it. `probe` returns the slot
of a key, or proves that no slot holds it. `insert` keeps the invariant
and every other entry. Neither function removes a key.

[find_key](../../core/examples/find_key.pel) finds a record by a key of any length. The
table holds record offsets, and the records lie in a byte slice. The
contract says that the returned record holds the key, or that no table
entry leads to a record with that key.

[store](../../core/examples/store.pel) is a key-value store with four public
functions. A `u64` slice holds the offsets of records, and a byte slice
holds the records one after another. Zeroed memory is an empty store.

- `store_set` appends a record and points the slot of the key to it. The
  new record holds the key and the value. Every other entry and record is
  unchanged, and no other slot holds the key.
- `store_get` returns the record of a key, or proves that there is none.
- `store_del` marks the slot of a key as removed. No slot holds the key
  afterwards. Searches pass over removed slots.
- `store_move` copies the live records into an empty store of any size.
  If it returns `true`, both stores hold the same keys and values. Use it
  to grow the table or to reclaim old records and removed slots.

The store copies and compares eight bytes at a time. Equal wide reads
give equal bytes, so the contracts still speak about single bytes.

A lemma keeps a large proof small. `store_set` changes memory several
times, and its lemmas compare only the states before and after.

[redis](../../core/examples/redis.pel) is a command server on top of the store. One
call to `redis_serve` reads one request from the front of a byte slice,
runs it and writes the reply. It returns the length of the reply and the
number of bytes it used. A reply of length 0 with used bytes means that the
input began with a negative count such as `*-1`. These bytes are skipped as in
Redis, and nothing changed.

- `GET`, `SET`, `DEL`, `EXISTS` and `PING` work in upper and lower case.
  Other commands get an error reply.
- The contract covers the request, the store and the reply together. The
  used bytes are exactly one request in the Redis format. As in the text of
  the protocol, a length may have leading zeros there; `redis-server` refuses
  them. A `GET` reply
  holds the value the store has for that key, or says that the store does
  not have the key. After `+OK` the store holds the new value. Every
  record of another key stays.
- `(0, 0)` means that the input holds no complete request. The store is
  unchanged. The contract does not say whether the rest is still missing
  or the input is malformed, and it does not promise that every valid
  request is accepted.
- The limits of Redis are not part of the contract. A length has at most nine
  digits, so a string can be longer than the 512 MB that Redis allows.
- `*0` gets an error reply. Redis ignores it.

[redis.c](../../core/examples/redis.c) is a small socket host for `redis_serve`. The
host itself is not verified. It has no expiry, no persistence and a fixed
memory size.
