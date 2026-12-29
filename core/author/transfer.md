# Checking an isolated call

An ordinary Pel build with `--isolate NAME` can expose a public machine entry for a helper used by the rest of the program. The public proof begins at that entry. The internal caller can branch to a short adapter immediately before it. The adapter can place arguments on the stack, save the caller's return address and save x15.

[transfer.py](transfer.py) produces a local claim and a separate offer for the internal branch, the adapter and its return path. The [transfer rules](../proof/transfer.thy) use the same Arm model as ordinary machine proofs. The existing recipients check the offer. [transfers.py](../tests/transfers.py) runs the workflow on a compiled program that passes a ninth word.

For a pure scalar helper, [invoke.py](invoke.md) can check the branch, body and return together in a single receipt.

## Choose the call and the public proof

Start with an independent verification of the public function against your local source. Save the JSON reply. Keep the corresponding executable and proof bundle.

```sh
bin/pel verify "$bundle" "$source" "$name" --program "$program" --python --json > accepted.json
```

Check that the reply accepted this name and executable. Select the file offsets of the internal `BL` instructions and the public entry in this same file. Use ordered decimal byte offsets. Include only calls to the same adapter. A call site needs no symbol. `--stack-words` counts argument words beyond x0 through x7. Use `--save-x15` when the adapter stores and restores x15.

For example, given two sites, one stack word and a saved x15, use the following selection from the repository root.

```sh
entry=$(python3 -c 'import json; print(json.load(open("accepted.json"))["program"]["at"])')
ref=$(python3 -c 'import json; print(json.load(open("accepted.json"))["receipt"]["Reference"])')
set -- --entry "$entry" --stack-words 1 --save-x15 "$first" "$second"
tool=core/author/transfer.py
python3 "$tool" extract "$@" --program "$program" --symbol "$name" --body "$bundle/body.bin" --out local.bin
python3 "$tool" show "$@" --reference "$bundle/reference.thy" > local.thy
python3 "$tool" claim "$@" --reference "$bundle/reference.thy" --reference-id "$ref" --out local
target/release/pel-accept --identify local > identity.json
```

Review the local statement and pin the `Claim` from this local identity. The statement includes the selected reference and uses the standard decoding and bridge theories. The claim builder regenerates the reference proof and checks its digest against `Reference` from the earlier receipt. The emitter recognizes generated `conforms` and `conforms_io` requests with a memory frame for writable slices or unchanged memory, including supported stack and argument lowering forms. An unsupported contract can fail during proof generation.

`extract` checks the named body, entry offset and continuous read-only mapping. The selected image is every byte in `[first, entry)`, including the gaps between call sites. Compare it with that slice of your own executable. The selected image ends before the public body. Keep the earlier checks of the program, body and reference with the local pin.

## Submit and receive

An author with the same selection, public reference and interval can generate the offer independently. The author needs no proof of the public body to do this.

```sh
python3 "$tool" submit "$@" --reference "$bundle/reference.thy" --image local.bin --out submission
```

Use your pinned local claim and your image in both checks. The internal interval normally has no named executable symbol. The adapter changes SP, so a stable-SP requirement would reject it.

```sh
pin=$(python3 -c 'import json; print(json.load(open("identity.json"))["Claim"])')
target/release/pel-accept --verify local "$pin" submission --image local.bin
python3 -I core/check/submission.py --verify local "$pin" submission --image local.bin
```

For a reusable transfer without a particular public contract, omit `--reference` and `--reference-id` throughout. This leaves the public body's behavior and the condition on its return as premises. Each mode uses a different local pin.

## What the theorem gives

The claim covers each selected forward branch and a nonempty adapter immediately preceding the public entry. It supports zero through twelve stack words when saving x15 and one through four otherwise. The proof decodes the selected instructions from the submitted image. Gap bytes are bound to the image but their execution is outside this theorem.

* `transfer_at` assumes a common load base, aligned protected code, address bounds and `call_ready`. The adapter's entire 16-byte-aligned frame below the original SP must be readable and writable. x15 and outgoing words must fit the machine word.
* `call_sent` gives the entry SP, return PC in x30, saved continuation and ordered argument words. The first four extra words come from x8 through x11. The next eight come from d0 through d7. The adapter preserves the other incoming registers, apart from x15 when used for copying. Memory outside its frame is unchanged. A separately loaded and protected public body remains loaded.
* `call_route` proves the epilogue for any normal return to its resume address with the lowered SP, unchanged adapter frame and the stated memory frame. The restored SP equals the original SP. x30 and the continuation PC both equal the internal call address plus four. A saved x15 is restored. Otherwise x15 retains the callee's value. All other registers, including all result words, and the flags and memory are exactly those at public return. The previous contents of stack scratch need no restoration.
* With the selected reference, `public_call` uses the earlier `request code` theorem, code placement, the public `admitted` conditions on the actual entry state, and separation of the public writable slices from the adapter frame. [returning.py](returning.py) derives the epilogue conditions from the public `expected` postcondition and these premises. Callee stack scratch below the lowered SP is allowed. The conclusion carries the same postcondition through ordinary `runs` or through `obeys` with the same system request, reply and answer rules.

The enclosing caller must still reach the selected branch and establish its arguments, permissions, frame separation and public preconditions. A system claim still depends on its service assumptions. The transfer proves no behavior of the surrounding program before the call or after its continuation.
