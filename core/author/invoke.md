# Checking a scalar call through its return

[invoke.py](invoke.py) checks one or more internal AArch64 calls of the same isolated Pel helper. A single receipt covers the selected branch instructions, any stack adapter, the actual helper body and the return to each continuation. The helper can be replaced and checked again. [invocations.py](../tests/invocations.py) exercises direct calls and a conditional minimum chosen from the first and ninth arguments.

## Use the program entry

The [`--calls` workflow](../../docs/reference.md#checking-calls-through-the-return)
derives the helper's definition, the sites and the adapter automatically.
Each recipient selects the source and its imports, public entry, helper and
executable. It recompiles matching named helpers as isolated functions and
compares the entire compiled payload and the helper placements with the file.
An incompatible build or ambiguous selection can prevent an exact match.
The compiler records forward call instructions in the placed caller code.
It skips flat isolated bodies and embedded data. The machine proof still
decodes the selected instructions and establishes the transfer at each site.

The receipt image starts at the beginning of the compiled payload, so it
includes bytes before the first branch. The execution claims start at the
branches. The JSON program digest identifies the local executable. It
does not extend the machine claim to the launcher or surrounding behavior.
The generated definition supports at most 16 specification parameters,
counting struct fields individually. Use `--calls` without `--watch`,
`--object`, `--image` or `--write-contract`.

## Choose explicit offsets

The lower-level commands below use the helper's ordinary generated effect
and source obligations. The effect must already determine one result.
An explicit result clause may be needed where `--definition --calls`
can derive that result directly from the implementation.

Build the program with `--isolate` for the helper. Choose its name, the public program entry in your source and the ordered decimal file offsets of the internal `BL` instructions. Each selected branch must precede and target the same adapter or direct entry. Count the argument words beyond x0 through x7. Use `--save-x15` if the adapter saves x15. For example, for two calls with one stack word and no saved x15, run the following commands from the repository root using fresh output paths.

```sh
tool=core/author/invoke.py
set -- "$name" "$first" "$second" --stack-words 1 --program "$program"
python3 "$tool" extract "$@" --out interval.bin
python3 "$tool" show "$source" "$entry" "$@" > policy.thy
python3 "$tool" claim "$source" "$entry" "$@" --out local
target/release/pel-accept --identify local > identity.json
```

Review the generated definitions and select the local `Claim` identifier. Check the source, entry, helper and offsets independently. The tool reads the named helper from the executable. It checks a continuous read-only mapping and extracts every byte from the first selected branch to the end of that helper, including gaps. The complete interval must be smaller than one MiB. The interval is internal to the executable, so supply your own copy with `--image`.

## Produce and check the proof

The author can generate the offer from the same selection and program. No earlier proof bundle is needed.

```sh
python3 "$tool" submit "$source" "$entry" "$@" --out offer
pin=$(python3 -c 'import json; print(json.load(open("identity.json"))["Claim"])')
target/release/pel-accept --verify local "$pin" offer --image interval.bin
python3 -I core/check/submission.py --verify local "$pin" offer --image interval.bin
```

After changing the helper, rebuild, check the offsets again and regenerate the local claim and interval. The claim identifies a logical statement. Different implementations of the same specification can have the same claim. The receipt also identifies the proved bytes.

## Read the statement

The local `invoked` predicate includes the ordinary source obligations `definition_ok`, the public `request` for the exact suffix beginning at the helper entry and one `invoke_at` for each selected branch. The [proof rules](../proof/invoke.thy) use the existing machine model. The proof must establish the source obligations and the helper's `conforms` theorem.

At each branch the code is assumed loaded at a common aligned base, within address bounds and protected against writes. The first eight input registers, x15 and outgoing words must fit machine words. SP is aligned to 16 bytes. An adapter needs read and write permission for its entire frame below SP. Direct calls use zero stack words and no frame. An adapter can pass up to four stack words without saving x15 or up to twelve with x15 saved. Its first four extra words come from x8 through x11 and the rest from d0 through d7.

The theorem gives actual machine runs from the branch to the public entry, through the body and back to the address of the branch plus four. It relates the entry registers and ordered stack words to the outgoing arguments. The public effect holds at return. Every permitted result for those inputs agrees with the final x0. SP is restored, x30 holds the continuation and a saved x15 is restored. Memory outside the adapter frame is unchanged. The original contents of that scratch space need no restoration.

This path needs a pure ordinary helper whose entry conditions follow from the branch assumptions and whose specification determines one scalar result with unchanged memory. A bound alone leaves the result open. Unsupported proofs can fail during submission. [Transfer](transfer.md) also covers conditional transfers for other public contracts. The caller still has to reach the selected branch and establish its inputs. Executing the gaps, the code after the continuation and the rest of the executable remains outside this statement.
