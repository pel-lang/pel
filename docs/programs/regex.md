# Regular expressions

[regex](../../core/examples/regex.pel) searches bytes with a regular expression in time linear in
the text. **It has no proof yet.** The conditions that a compiled program and the tables
of the search must keep are written as the specification functions `program` and `cache`.

```
regex_parse(prog: &mut [u32], work: &mut [u32], pattern: &[u8], flags: usize) -> (Reply, usize)
regex_open(prog: &[u32], work: &mut [u32]) -> usize
regex_find(work: &mut [u32], text: &[u8], from: usize) -> (usize, usize)
regex_groups(prog: &[u32], work: &mut [u32], text: &[u8], slots: &mut [u64]) -> usize
```

- `regex_parse` writes a program into `prog`. The number is its length, or the place of
  the error in the pattern. A repetition copies its operand, so `prog` limits the size
  and with it the time of a search. `Full` means that a slice is too short.
- [regex_open](../../core/examples/regex_fast.pel) prepares `work` for a program and copies it there.
  It returns 0, or the number of words that `work` needs at least. More words make a
  search with many states faster, up to about a million.
- `regex_find` gives the start and the end of the first match at or after `from`. Of
  several matches at the same place it takes the one that Perl would take. The start is
  2^64 - 1 if there is no match, and then the second number is 1 if `work` was not opened.
  `regex_first` only gives a place between the two, which takes less time.
- `regex_find` builds a deterministic automaton while it reads the text and forgets it
  when `work` is full. If that happens too often, it follows all threads instead, as
  [regex_search](../../core/examples/regex_threads.pel) always does. It skips to places where a
  match can begin, or to lines that contain a literal part of the pattern.
- `regex_groups` takes the bounds of a match in the first two slots and writes the bounds
  of all groups. It needs a `work` of its own.
- The syntax has literals, `.`, classes such as `[^a-f\d]` and `[[:alpha:]]`,
  `\d \w \s \b` and their opposites, `^ $ \A \z`, groups with and without a number,
  alternatives, `* + ? {m} {m,} {m,n}` with a lazy form, and `(?i)`, `(?m)`, `(?s)`. The
  same are bits 0, 1 and 2 of `flags`. With bit 4 no part of a match can be a line end.
- It works on bytes. A character beyond ASCII counts as one item outside a class and is
  refused inside. Names of groups are read and ignored.
- `Unsupported` stands for references, look-around, and class forms that other
  engines read in different ways, such as `[a&&b]` and `[a[b]]`.

[lines](../../core/examples/regex_tool.pel) prints the lines that match, like `grep -E`:

```sh
pel build core/examples/regex_tool.pel lines --out lines
./lines -n 'error|warning' log.txt
```

`-i` ignores case, `-c` counts lines, `-n` adds line numbers and `-v` selects the other
lines. With several files each line starts with the name of its file. The status is 0 if a
line was found, 1 if none was and 2 after an error. A line can have up to 16 MiB, or the
size given with `--room room=BYTES`.

The results are the same as those of the Rust crate `regex` 1.13.2 with `unicode(false)`
on random patterns, with all groups, and as those of PCRE2 10.49 where the two mean the
same.

Speed in GB/s when all matches in 50 MB of manuals and Rust source are found, on an M4 Pro
that was busy with other work, CPU time, best of 4 runs. PCRE2 uses its compiler. Without
a literal part all patterns run at the speed of the automaton.

| Pattern | Matches | Pel | Rust `regex` 1.13.2 | PCRE2 10.49 |
| --- | ---: | ---: | ---: | ---: |
| `implementation` | 1,754 | 19 | 27 | 25 |
| `Sherlock Holmes` | 0 | 21 | 46 | 42 |
| `(?i)environment` | 3,011 | 17 | 11 | 10 |
| `[a-z]+ing` | 132,466 | 2.1 | 0.67 | 0.62 |
| `\w+@\w+\.\w+` | 1,341 | 18 | 3.2 | 0.66 |
| `\d{4}-\d{2}-\d{2}` | 1,314 | 3.9 | 3.7 | 16 |
| `[a-z]+` | 6,573,205 | 0.16 | 0.16 | 0.38 |
| `[0-9a-f]{8,}` | 9,561 | 0.73 | 0.64 | 0.50 |
| `error\|warning\|fatal` | 12,948 | 3.8 | 10 | 1.3 |
| eight words such as `read\|write` | 35,642 | 1.8 | 7.8 | 0.49 |
| `"[^"\n]*"` | 203,937 | 0.71 | 2.8 | 6.4 |
| `(?:[a-z]+ ){8}zz9` | 0 | 23 | 48 | 0.37 |
| `(?m)^\s*#\s*include` | 17 | 0.77 | 37 | 2.6 |
