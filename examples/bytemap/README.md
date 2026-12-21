# Byte map

Start with a zeroed byte slice of at least 4,096 bytes. The caller owns
the storage. Keys and values contain up to 255 bytes each, including
zeroes. Empty keys and empty values are valid.

| Export | On success |
| --- | --- |
| [`map_put`](map_put.pel) | Insert a key or replace its value. |
| [`map_read`](map_read.pel) | Write the length at `out[0]` and the value immediately after it. Leave the rest of the buffer untouched. Supply at least 256 bytes. |
| [`map_delete`](map_delete.pel) | Remove the entry and reclaim its space. |

All three return 0 on success. Status 1 means the key was absent, 2
means the selected page has too little space, and 3 means the search
encountered malformed data. On failure the entire writable slice stays
unchanged, including on a replacement that would exceed capacity.

Pel callers can also [borrow the value](map_get.pel) from the table.
Finish using the slice before modifying the table. The
[lookup client](../../hol/clients/map_take.pel) saves a byte before it
removes the entry. [kvcli](../kvcli) uses the borrowed slice to build
a reply.

## Layout and guarantees

Each complete 4,096-byte page starts with a little-endian 16-bit count
of used bytes after the header. The entries follow without gaps. An
entry stores two one-byte lengths, then the key and value. A
[rolling hash](hash.peli) selects one page. A full page can reject an
insert even if other pages have space. A partial page at the end of
the table is unused.

The contracts specify search and replacement in terms of this layout.
Search stops at the first matching key. It does not validate the rest
of a page. Use storage initialized by the caller and updated only
through the library. Deletion makes space available for reuse and
does not promise to clear retired bytes.

The [test runner](../../hol/bytecheck.py) also checks the native exports
against an independent dictionary, including collisions, failed growth
and reuse. See the [command checks](../kvcli#checks) to run it.
