# Notes in a file that survives a crash

[notes](../../core/examples/notes.pel) keeps lines in a log file:

```sh
pel build core/examples/notes.pel
printf 'first\nsecond\n' | ./notes notes.log
```

It prints the notes in the file, then appends each input line. It prints the
number of a note only after the note is synced. [disk](../../core/examples/disk.pel)
creates the file under another name, syncs it, renames it and syncs the
folder. After a crash it finds the last complete frame, writes it again, cuts
the rest and syncs. A lock keeps a second program out. On macOS the sync call
is `F_FULLFSYNC`.

A test stops this program at each write, sync, rename and cut, with power loss
or without, and with failed syncs. After every restart the confirmed notes are
there, unchanged and in order. The test found each protection it removed,
except the cut of a damaged tail. `test_notes_tail` covers that one: a torn note
can contain the bytes of a valid frame, and without the cut the next note can
make this frame valid. Then a note appears that nobody entered. The simulated
disk is a model, not a real one.
