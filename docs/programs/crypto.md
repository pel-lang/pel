# Encryption and TLS

**Do not protect real data with this code.** It has no proof, and nobody has reviewed
these programs for use in production. They exist to test the language. The same holds
for [TLS](#a-server-for-tls-13).

[chacha](../../core/examples/chacha.pel) encrypts and authenticates messages as RFC 8439
describes, and [poly](../../core/examples/poly.pel) computes Poly1305 alone.
[curve](../../core/examples/curve.pel) computes the shared secret of RFC 7748.

```
chacha_seal(out: &mut [u8], secret: &[u8], extra: &[u8], text: &[u8]) -> Seal
chacha_open(out: &mut [u8], secret: &[u8], extra: &[u8], text: &[u8]) -> Seal
chacha20(out: &mut [u8], secret: &[u8], count: usize, text: &[u8]) -> Seal
poly1305(tag: &mut [u8], key: &[u8], text: &[u8]) -> Poly
x25519(out: &mut [u8], secret: &[u8], point: &[u8]) -> Curve
```

- `secret` holds the 32 bytes of the key and then the 12 bytes of the nonce. A
  nonce must never be used twice with the same key. The program cannot check this.
- `chacha_seal` writes the encrypted text and then the tag of 16 bytes. `extra` is
  authenticated but not encrypted. The output cannot replace the text in place.
- `chacha_open` checks the tag before it writes anything. After `Forged`, and after
  every other error, `out` is unchanged.
- `Shape` means that the secret does not have 44 bytes or that the text is too short
  for a tag. `Space` means that `out` is too short, and `Long` that the text needs
  more than 2^32 blocks.
- `x25519` takes 32 bytes for each input, the public point 9 included. `Zero` means
  that the shared secret is zero, which happens only for points of small order. A
  protocol should stop there.
- After the call, no key and no intermediate value is left on the stack or in a
  register: the functions are marked [`cleared`](../reference.md#clearing-what-a-call-leaves-behind).
  That section says what this does not cover.

No branch and no address should depend on a key or a text, apart from the answers
`Forged` and `Zero`. No contract can say this yet.

The machine code has only these two branches on secret values. Arm promises data
independent timing for the instructions on a list, while the DIT bit of the processor
is set, which is up to the caller.

In `chacha20`, `chacha_seal`, `chacha_open`, `poly1305` and `x25519`, every
instruction that works on a secret is on this list. Values that do not fit into the
general registers wait on the stack, or in vector registers while another function
runs.

[A check](../../core/tests/leaks.py) follows the secrets through the machine code. A test fails
if there is another branch or an address that depends on a secret, or an instruction
with a secret that is not on the list. The check is not a proof.

**Open question:** in a statistical test on an M4 Pro, `poly1305` with a key of
zeros differs by about 0.1 ns for each call from other keys, also with DIT set. The
C version does not. The machine code has no branch, address or division that
explains it. The `fmov` do not explain it either: with `ins` and `umov` in their
place, which are on the list, the difference stays. So the cause is not known.

The specification functions state the result of the RFCs. The compiler has not
checked them against the code. [A script](../../core/tests/crypto.py) evaluates them on the
vectors of the RFCs. The tests compare the programs with the same vectors, with
C versions for short and random inputs and with changed messages, with guard pages
around the slices. [Another test](../../core/tests/limbs.c) gives the field operations the
largest limbs that they allow, because random points almost never lead there.

Speed on an M4 Pro on a shared machine, minimum of many runs. C is a plain version
with `clang -O3`, OpenSSL is 3.6.5 from Homebrew.

| | Pel | C | OpenSSL | OpenSSL without vectors |
| --- | ---: | ---: | ---: | ---: |
| `chacha_seal`, 64 bytes, GB/s | 0.28 | 0.38 | 0.31 | 0.31 |
| `chacha_seal`, 1 KiB | 0.54 | 0.69 | 1.68 | 0.71 |
| `chacha_seal`, 16 KiB | 0.57 | 0.73 | 2.12 | 0.77 |
| `x25519`, per second | 39,200 | 60,500 | 52,400 | 52,400 |

## A server for TLS 1.3

**Do not protect real data with this code.** It has no proof, and nobody has reviewed
these programs for use in production.

[tls](../../core/examples/tls.pel) is the server side of RFC 8446 as a machine of states. It has
no socket, no clock and no source of random bytes: bytes go in, bytes come out.

```
tls_open(t: &mut [u8], fresh: &[u8]) -> Tls
tls_accept(t: &mut [u8], out: &mut [u8], input: &[u8], id: &[u8]) -> (usize, Tls)
tls_receive(t: &mut [u8], out: &mut [u8], input: &[u8]) -> (usize, Tls)
tls_send(t: &mut [u8], out: &mut [u8], text: &[u8]) -> (usize, Tls)
tls_end(t: &mut [u8], out: &mut [u8]) -> (usize, Tls)
tls_made(t: &[u8]) -> usize
tls_alerts(t: &[u8]) -> (usize, usize)
```

**`fresh` must hold 64 new random bytes for every connection**, from the source of the
operating system. 32 of them become the random number of the server and 32 its private
key for this connection. With the same bytes twice, two connections share a key, and
one of them can give away the other. The program cannot check this; it only refuses a
random number of zeros.

- `t` holds one connection in 8,896 bytes. `id` is the 32 bytes of the Ed25519 key,
  then each certificate with its length in three bytes before it, the own one first.
  `out` needs 16,640 bytes, in `tls_send` 22 more than the text for every 8,192 bytes.
- `tls_accept` runs the handshake until it says `Open`. Then `tls_receive` takes over.
  Both read at most one record and return how many bytes they used. `tls_made` says how
  many bytes they wrote. `Need` asks for more input, `Go` for the next call.
  `tls_send` takes as much of the text as `out` has room for and returns how much.
- `Send` means that `out` is for the socket, `Data` that it is text of the client.
  After `Fail`, send what is in `out` and close the socket. `tls_alerts` returns the
  alert that was sent and the one that was received.
- `End` means that the client sends nothing more. `tls_end` ends the own side.
  `Wrong` means a wrong call, for example `tls_send` before `Open`, or an `id` that does
  not fit. `Space` means that `out` is too short; nothing has changed then.
- What the calls write must reach the socket in the order of the calls and only once.
  `tls_receive` may run while older bytes still wait.
- `t` holds no addresses, so it may move. Then set the old copy to zero. **Two copies
  that both send would use a nonce twice**, and that breaks the encryption.
- After `Fail` the keys are already gone. If the socket does not take the alert, close it.

It speaks one version, one suite (`TLS_CHACHA20_POLY1305_SHA256`), one group (X25519)
and one kind of certificate (Ed25519, up to about 8,000 bytes in total). It asks for a
new hello if the client offers X25519 without a share, and it takes new keys when the
client asks for them. There is no resumption, no early data and no certificate of the
client. Everything else ends with the alert of the RFC. A hello above 8,192 bytes ends
with `illegal_parameter`. Extensions that the server does not use, such as the names of
hosts and protocols, are not answered and not checked further. A client that sends early
data gets `bad_record_mac`. Browsers usually do not take Ed25519 certificates.

No text of the client comes out and `tls_send` refuses before the Finished message of the
client is right. Keys are set to zero in `t` as soon as they are no longer needed, and
all of them at the end. **Copies can stay in registers and on the stack.** The compiler
moves values there, and the language has no way to clear them yet. The last text that
`tls_send` sealed stays in `t` until the next one or the end.

The other new programs are [sha512](../../core/examples/sha512.pel),
[hkdf](../../core/examples/hkdf.pel) (`hmac_sha256`, `hkdf_expand`) and
[ed25519](../../core/examples/ed25519.pel):

```
ed25519_public(out: &mut [u8], seed: &[u8]) -> Ed
ed25519_sign(out: &mut [u8], seed: &[u8], text: &[u8]) -> Ed
```

`ed25519_sign` computes the public key from the seed itself. With a public key from the
caller, two signatures of one text under different keys would give away the secret.

[The check](../../core/tests/leaks.py) follows the keys through the machine code. It finds no address
that depends on a key and three branches: a forged record, a wrong Finished and a shared
secret of zero. **The check does not see branches on the type and the padding of a
decrypted record**, because it counts `out` and the buffer for messages as public. These
branches exist, and the RFC allows them.

[The tests](../../core/tests/tls.py) contain a client of their own that sends wrong messages. They
change every byte of the hello, of the Finished message and of a record, cut all three
at every byte, compare the keys with RFC 8448 and the signatures with RFC 8032, and run
the server on the loopback address against `openssl s_client` and the `ssl` module of
Python.
