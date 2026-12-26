# Reading JSON

For a stream of records, [`json_lines`](#selecting-values-from-json-lines)
can extract a field or an array element from each line of standard input.
[`json_batch`](#importing-json-lines-into-a-b-tree) uses that same path
to store complete records by key in one transaction.

[tape](../../core/examples/tape.pel) parses a JSON text and writes the positions of
its tokens into a `u32` slice. The contract fixes each entry: a token
starts at entry `k`, and exactly `k` tokens start before it. The four
helpers read strings, literals, digits and numbers.

[document](../../core/examples/document.pel) reads a JSON text into a tape that a program
can use without reading the text again. `json_read(tape, out, text)` returns a
code and a number. The proof covers `json_read` with everything it calls: it
stays inside its slices, never overflows and always ends. If the code is `Ok`,
the text is valid JSON and the tape represents it: `represents(tape, out, text,
number)`, as [value](../../core/examples/value.pel) defines it. If it is `Invalid`, the text is
not valid JSON. If it is `Full`, the text is not valid or the tape is shorter than
the text plus 200 words. If it is `Range`, the number at that place is too large for
a double. In short: **if `json_read` says `Ok`, the tape holds the value of the
text, and if it does not, the reason that it gives is right.** What this does not
cover is listed below. All of it is tested as well, against the JSONTestSuite and
against Python on random and changed documents.

- `tape` holds two 64-bit words for each value, in document order. The first
  value starts at word 2. A key stands before its value. Word 0 is the length
  of the tape and word 1 the number of bytes used in `out`.
- The low byte of the first word is a tag. The bits above it are a size.

| Tag | Value | Size | Second word |
| --- | --- | --- | --- |
| `n` `t` `f` | null, true, false | 0 | 0 |
| `u` | integer from 0 to 2^64 - 1 | 0 | the integer |
| `i` | integer from -2^63 to -1 | 0 | two's complement |
| `d` | number with a fraction or an exponent | 0 | nearest IEEE double |
| `D` | integer outside both ranges | 0 | nearest IEEE double |
| `"` | string that stands in the text as it is | bytes | offset in the text |
| `s` | string copied to `out` | bytes | offset of the decoded bytes in `out` |
| `[` `{` | array, object | elements, pairs | word after its last value |

- A string with escapes always has the tag `s`. A string without them can have it
  too, for example `"é"`.
- `Ok` comes with the length of the tape. `Invalid` comes with the place of the
  error. The text must be UTF-8, and an escaped surrogate needs its partner.
  This is stricter than the grammar of RFC 8259, which allows a lone surrogate.
  A byte order mark is an error.
- `Range` means that a number is too large for a double. The parser never turns
  it into an infinity. It stops there, so the rest of the text may be invalid.
  A number too small for a double becomes the nearest one, which can be zero.
- `-0` is the integer 0 and loses its sign. `-0.0` is a double and keeps it.
- `Full` means that the tape is too short. For a valid text of `n` bytes,
  `n + 200` words are enough. With that size, `Full` means that the text is not
  valid. `out` needs `n` bytes. There is no limit on depth.

[get](../../core/examples/get.pel) is a program that uses the tape:
`json_get FILE KEY KEY ...` prints the value that stands under these keys.

```
pel build core/examples/get.pel json_get --out json_get \
    --room tape=134221824 --room out=16777216 --room room=16777216
printf '%s' '{"user":{"name":"Zo\u00eb","age":41}}' > user.json
./json_get user.json user name      # Zoë
./json_get user.json user age       # 41
./json_get user.json user mail      # nothing, status 1
```

These sizes are enough for a file below 16 MiB: `tape` needs eight bytes for each
byte of the file and 1,600 more.

It reads the file, calls `json_read` and follows the keys with `find` from
[find](../../core/examples/find.pel). Its contract speaks only about the bytes that were read,
the arguments and the output, and has no condition on the tape. **If
`json_get` ends with status 0, the output is the value under the keys.** That the
bytes come from the named file is not part of the contract. The start code and the
program file that `program.py` puts around `json_get` are tested, not proved.

| Status | What the contract says |
| --- | --- |
| 0 | the text is valid, and the output is the value under the keys and a line end |
| 1 | the text is valid, and there is no value under the keys. An array has no keys |
| 2 | the value is an array, an object, a number with a fraction or an exponent, or an integer beyond 64 bits |
| 3 | the text is not valid JSON |
| 4 | a system call failed, the file is missing or too long, or no file is named |
| 5 | the text has a number that is too large for a double |

- **What it does not do:** it prints no list, no object, no number with a fraction or
  an exponent and no integer beyond 64 bits. It cannot reach an element of a list.
- Without keys the value is the whole text: `7` gives `7`, `{}` gives status 2.
- With status 4 the output can be cut off, if a write failed. A text that is too
  long gives no output.
- A string is printed decoded, without quotes, also if it has escapes. The output
  can hold a line end or a zero byte if the string does. Integers are printed in
  decimal, `-0` as `0`.
- **Of two equal keys the last one counts**: `{"a":1,"a":2}` gives 2 for `a`. RFC
  8259 leaves this open. JavaScript, Python and Go do the same, yyjson and
  simdjson take the first one.
- Keys are compared decoded and byte by byte, so `{"\u0061":1}` has the key `a`,
  but the two ways to write `é` in Unicode differ. Each key is an argument of its
  own, so a key can hold a dot.
- `find(tape, out, text, entry, key)` returns `Value` and the entry of the value,
  `Missing`, or `NoObject` if there is no object at `entry`. The caller has to keep
  `represents`: tape, `out` and text are as `json_read` left them. The code does
  not check this. With another tape there is no memory safety either.
- `find` always looks at all keys of the object and jumps over the values. In
  twitter.json one call takes 20 to 30 ns for a tweet with 24 keys, where
  `json_read` takes about 2,000 ns for the tweet (Apple M4 Pro). Ten fields are ten
  such walks.
- [members](../../core/examples/members.pel) holds the words of the contract, `member`, `spells`
  and `bearer`, and the lemmas about the walk from key to key.

[value](../../core/examples/value.pel) states what the text and the tape mean, without any
code of the parser.

- `state` follows RFC 8259 byte by byte, with the open arrays and objects and
  the position inside a string or number. It also checks UTF-8 and pairs of
  escaped surrogates. `valid` says that the whole text is one JSON value.
- `starts` marks the first byte of each value and key. `count` numbers them, so
  the entry of a value on the tape follows from its place in the text.
- `decimal`, `letter` and `members` describe integers, decoded strings and the
  number of elements. Keys that occur twice are both kept, in order.
- `same` compares one value of the text with its entry on the tape. A tape
  represents a text if this holds for every value.
- `same_double` says that a double is the nearest one to the exact decimal, ties
  to even. It uses integers only. `huge` says that a number exceeds the range.

The contract of `json_read`, with `(reply, place)` as its result:

```
reply == Ok ==> place <= tape.len() && represents(tape, out, s, place)
reply == Invalid ==> valid(s) == false
reply == Range ==> too_large(s, place)
reply == Full ==> too_short(tape, s)
```

A receiver of the program reads it in this form. `r 0` and `r 1` are the address and
length of `tape`, `r 2` and `r 3` of `out`, `r 4` and `r 5` of the text. `h` is the
memory before the call and `after` the memory after it.

```
(answer = 0) ==> spec_represents after (r 0) (r 1) after (r 2) (r 3) h (r 4) (r 5) answer1 = 1
(answer = 1) ==> spec_valid h (r 4) (r 5) = 0
(answer = 2) ==> spec_too_large h (r 4) (r 5) answer1 = 1
(answer = 3) ==> spec_too_short after (r 0) (r 1) h (r 4) (r 5) = 1
```

The claim holds no function names. It is about the whole machine code of
`json_read` with everything it calls, not about a smaller entry function.

Each answer occurs. `test_json_answers` runs these four cases and evaluates the
contract on the result:

| Text | Tape | Answer | Place | Meaning |
| --- | --- | --- | --- | --- |
| `[1, 2.5]` | `text.len() + 200` | `Ok` | 8 | the tape holds the array, 1 and 2.5 |
| `[1,]` | `text.len() + 200` | `Invalid` | 3 | not a JSON text |
| `[1e400]` | `text.len() + 200` | `Range` | 1 | the number at byte 1 is too large |
| `[1, 2.5]` | `text.len() + 20` | `Full` | 0 | the tape is too short |

`represents` says that the text is valid and that every value is on the tape, with
the nearest double for each number that is not stored as an integer. The limits of
the contract:

- The caller has to keep the conditions: `out` is at least as long as the text, the
  three slices do not overlap, and lengths are below 2^48. The machine code does not
  check them.
- The claim is about the bytes of the machine code in the model of the processor. It
  assumes what [the trust boundary](../../core/README.md#trust-boundary) lists: that the model is right,
  and the loader, the host code and the operating system.
- For the tag `D` the tape holds the nearest double, so digits of the integer can be
  lost. The tag says so.
- `1e-400` gives `Ok` and the double 0.0, which is the nearest one.
- The reader rounds with integers only, so the rounding mode of the processor (`FPCR`)
  does not matter to it. It does matter to a program that then calculates with the
  doubles.
- `Range` names a number whose nearest double would be infinite. The rest of the
  text need not be valid.
- `Full` never comes for a valid text if the tape has `s.len() + 200` words.
- The place that comes with `Invalid` is only a hint.
- `-0` is the integer 0, so its sign is lost. `-0.0` is a double and keeps it.
- A string without escapes may also have the tag `s`, as the present reader does
  for `"é"`. `"` may point to equal bytes elsewhere in the text.

An agent that did not write the contract compared `valid` with a grammar from the
RFCs on 34 million texts and tried 60,000 altered tapes.

The proof has these parts:

- [nesting](../../core/examples/nesting.pel): lemmas about the invariant `standing`, which
  connects the tape with the text read so far. Each event keeps it: a value
  without elements, a comma, an opening and a closing bracket, white space. At
  the end of the text it gives `represented`.
- [events](../../core/examples/events.pel): one lemma for each path of the reader's loop,
  with the closing bracket that the reader expects.
- [integer](../../core/examples/integer.pel): lemmas about reading up to eight digits at
  once.
- [reader](../../core/examples/reader.pel): the states of the main loop. `loose` holds after
  a value and between tokens, `tight` where the reader waits for a value or a
  name, `named` before a colon.
- [spelling](../../core/examples/spelling.pel): `decode`, which reads strings with escapes
  and characters beyond ASCII. The entry and the bytes in `out` satisfy
  `same_string`. If it refuses a string, the text is not `valid`.
- [dotted](../../core/examples/dotted.pel): the exact value and exponent of a number, from
  the digits that the reader has seen.
- [reading](../../core/examples/reading.pel) and [rounds](../../core/examples/rounds.pel): from a rounded
  fraction to `same_double`, or to `huge` if the double would be infinite.
- [refusals](../../core/examples/refusals.pel): one lemma for each kind of refusal. The text is
  not `valid` after a wrong character in the place of a value, a name, a colon or
  a comma, a wrong closing bracket, a number without a digit where one must
  come, an unknown word, or an end inside a container. The other lemmas say
  that a valid text needs two bytes for each value, so `Full` means `too_short`.

`core/tests/meaning.py` evaluates these definitions on the results of the
compiled parser and compares them with Python. It also changes single bits of
correct tapes and checks that `same` notices each change of the value.

[double](../../core/examples/double.pel) rounds a decimal to the nearest double, ties to
even. It multiplies by a table of powers of five. If more than 19 digits leave
two candidates, it compares the exact numbers.

- **Proved:** `scaled` takes a 64-bit number and a power of ten and returns the
  nearest double, ties to even. `rounded_to` in
  [halfway](../../core/examples/halfway.pel) states this with the same `before` and
  `behind` as `same_double`.
- **Proved:** `precise` reads digits of any length, with a point and an
  exponent, and returns the nearest double of their exact value.
  [limbs](../../core/examples/limbs.pel) has the long numbers, [scan](../../core/examples/scan.pel)
  the meaning of the text, and [exact](../../core/examples/exact.pel) shows that the first
  770 digits and one more for the rest decide the comparison.
- `json_read` calls `rounding` for a number with at most 19 digits and a power of ten
  in the table, and `precise` or `scaled` for the others.

[reading](../../core/examples/reading.pel) leads from the results of these functions to the
words of the contract of `json_read`: `nearest_double` or `huge`.

[powers](../../core/examples/powers.pel) has the table and its proof. The kernel checks all
651 rows: each row follows from its neighbour by a factor of five, and a second
table bounds the error. Two fractions beside each power show that no 64-bit
number brings the product so close to an integer that the error could matter.
[nearest](../../core/examples/nearest.pel) turns this into the rounding and treats the ties.
The method is that of Eisel and Lemire (Number Parsing at a Gigabyte per Second,
2021). That it needs no second attempt is the result of Mushtak and Lemire (Fast
Number Parsing Without Fallback, 2023).

## Selecting values from JSON Lines

[`json_lines`](../../core/examples/json_lines.pel) takes one path and writes
one JSON value per input line. For example, this extracts the price of the
first item in each order.

```sh
pel build core/examples/json_lines.pel json_lines --out json_lines
printf '%s\n' '{"items":[{"price":18446744073709551617}]}' \
              '{"items":[]}' \
              '{"items":[{"price":3.7500e-2}]}' |
    ./json_lines '["items",0,"price"]'
```

```text
18446744073709551617
null
3.7500e-2
```

The path is a JSON array. A string selects an object key and an integer
selects a zero-based array index. Thus `["0"]` and `[0]` mean different
things. Use `[]` for the whole record. Indices range from 0 through
2^64 − 1. The reader treats `-0` as 0. Fractions and exponents are invalid
in indices. Keys match after decoding JSON escapes, including `\u0000`.
If a key occurs more than once, the last match wins.

Each missing key, out-of-bounds index or step on the wrong type gives
`null`, just like a selected JSON null. On a match the program copies the
value directly from the input, with its quotes, escapes, number spelling
and any white space inside arrays or objects. The program adds one LF.
For example, a selected string containing `\n` stays on one output line.

The program reads the path once and reuses fixed buffers for successive
records. It processes each complete line as it arrives and accepts a final
line without LF. Each record may contain up to 1 MiB before LF, including
any CR. Empty input succeeds with no output. A blank line is invalid.

| Status | Meaning |
| --- | --- |
| 0 | All records were processed. |
| 1 | A record exceeded the size limit, failed JSON validation, or contained a number outside the reader's range, even in an unselected field. |
| 2 | The path was missing, invalid or longer than 16 KiB, or the command received extra arguments. |
| 3 | A read, write or internal operation failed. A failed write can leave a partial line. |

The command validates the whole record with `json_read` before emitting
a value. On a bad record it stops, reports the one-based line number on
standard error and leaves earlier results on standard output. Closing the
downstream end of a pipe can terminate the command with `SIGPIPE`.

The [native tests](../../core/tests/json_lines.py) compare results with
Python and exercise fragmented input and I/O failures. The command is
unproved.

## Importing JSON Lines into a B-tree

[`json_batch`](../../core/examples/json_batch.pel) reads JSON Lines from
standard input and writes a binary RESP2 transaction for
[`btree FILE batch`](btree.md#commit-several-changes-together). In Bash,
run the following in a directory with no existing `orders.db`.

```bash
set -eo pipefail
pel build core/examples/json_batch.pel json_batch --out json_batch
pel build core/examples/btree_tool.pel btree --room state=8388608 \
  --room area=33554432 --room room=134217728 --out btree
./json_batch '["order","id"]' <<'END' | ./btree orders.db batch
{"order":{"id":"A"},"total":4.00}
{"order":{"id":"B"},"total":5.50}
{"order":{"id":"A"},"total":4.25}
END
./btree orders.db get A
```

The last command prints `{"order":{"id":"A"},"total":4.25}`. Each record
replaces the value at its key. When several records have the same key,
the last wins. Other keys in an existing store stay in place.

- The path, record limits and exit statuses follow `json_lines` above.
  The selected value must be a JSON string. Its decoded UTF-8 bytes form
  the key, from 0 to 512 bytes. Escaped zeros, tabs and newlines work.
  A missing key, a key of another type or a longer key gives status 1.
- The value contains the original record without its LF or CRLF
  terminator. This preserves white space, escapes and number spelling.
  A final record without LF is accepted.
- After checking the path, `json_batch` writes `MULTI`, one `SET` per
  record, then `EXEC` only after a clean end of input. Empty input gives
  an empty transaction. On a bad record or read error, the importer
  stops before `EXEC`. The B-tree rejects the incomplete batch and
  retains the previous committed entries.

Check the status of both commands. If a program feeding `json_batch`
fails after a complete record, the importer can see ordinary EOF and
the B-tree can commit that prefix. Shell `pipefail` reports the failure
but cannot undo a commit. For such a source, save its output to a file
and check its exit status before importing the file.

The [native tests](../../core/tests/json_batch.py) compare RESP2 frames
and reopened B-tree dumps with Python, including after an invalid final
record or a broken pipe. The importer and the B-tree remain unproved.
