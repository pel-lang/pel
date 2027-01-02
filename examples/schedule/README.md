# Schedule dependent jobs

Read a build graph on standard input and list ready jobs in critical path
order. A worker can claim a job, finish it with a ticket, or discover that
a later edit cancelled its work. The scheduler keeps state in memory.
It does not run commands.

```sh
work=$(mktemp -d)
pel build examples/schedule --objects "$work/objects" -o "$work/schedule"
"$work/schedule" <<'END'
put parse 3
put link 7
put lint 5
need link parse
ready
claim parse
finish 1
ready
END
```

```text
ok
ok
ok
ok
ready	parse=10	lint=5
ticket	1
ok
ready	link=7	lint=5
```

Finishing `parse` unblocks `link`. While both are unfinished, the longest
path through `parse` costs 3 + 7. Ties go to the lexicographically smaller name.

## Commands

Each input line gets one tab-separated reply. The scheduler accepts spaces,
tabs and carriage returns between fields. Lines can be up to 512 bytes.
Use 1 to 120 ASCII letters, digits, dots, underscores, slashes or hyphens
for a name. An invalid command gets an error reply. Allocation or I/O
failure ends the session.

| Request | Effect |
| --- | --- |
| `put NAME COST` | Create a job or set its cost, an integer from 1 to 1,000,000. A change invalidates the job and all its consumers. |
| `need TARGET SOURCE` | Require SOURCE before TARGET. Both must exist. Cycles and duplicate edges are rejected. |
| `cut TARGET SOURCE` | Remove the dependency. Adding or removing a dependency invalidates TARGET and its consumers. |
| `touch NAME` | Invalidate a job and its consumers, cancelling their active tickets. |
| `drop NAME` | Remove the job and all incident edges. Invalidate its consumers. |
| `ready` | List idle jobs with no unfinished prerequisites, highest rank first. |
| `claim NAME` | Start a ready job and return its ticket number. |
| `finish N` | Complete a ticket once. Cancelled and retired tickets stay invalid. |
| `ticket N` | Show the job, original cost and ticket state. A removed job displays as `-`. |
| `status NAME` | Show the cost, state, counts of prerequisites and consumers, and active ticket or zero. |
| `stats` | Count live jobs, edges and tickets issued since startup. |

[The graph](graph.pel) stores jobs in a [pool](../../lib/pool.pel).
Edges and tickets hold keys. Removing a job invalidates its keys even
if a new job uses the same name or storage slot. The scheduler retains
the history of every ticket until exit. A pool lookup returns `some(job)`
for a live key and `none` once the job is removed. A retired ticket still
reports its original cost. Trying to finish it returns the `stale` error.

Adding an edge borrows both jobs with `get_pair_mut` and reserves
space in both adjacency lists before appending to either one.

[The planner](plan.pel) visits each live job by shared reference and
collects the keys of unfinished jobs. It works back from the last
consumers to their prerequisites. Before borrowing a prerequisite for
editing, it copies the key and rank it needs from the consumer. For each
edge it keeps the greater of the current rank and the downstream rank
plus the job's cost.

## Check the rank update

```sh
pel check examples/schedule extend_path --exact-result --out "$work/proof"
pel verify "$work/proof" examples/schedule/extend_path.peli \
    --object "$work/objects/pel.program.o" --program "$work/schedule" --python
```

The [declaration](extend_path.peli) covers all three word inputs. Addition
overflow returns zero and error 75. Both readers check the instructions in
the object and executable. The graph traversal, ticket protocol, allocation,
I/O and complete program remain open.
