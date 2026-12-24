import argparse
import random
import struct
import subprocess
import tempfile
from pathlib import Path

NO_KEY, OTHER_KEY, NO_CERT, NOT_OURS, TOO_LONG = range(1, 6)


def openssl(*args):
    run = subprocess.run(["openssl", *map(str, args)], capture_output=True, check=True)
    return run.stdout


def pair(work, name, kind=("ed25519",)):
    key, cert = work / f"{name}.key", work / f"{name}.crt"
    options = [x for y in kind[1:] for x in ("-pkeyopt", y)]
    openssl("genpkey", "-algorithm", kind[0], *options, "-out", key)
    openssl(
        *("req", "-x509", "-key", key, "-out", cert, "-days", "2"),
        *("-subj", f"/CN={name}"),
    )
    return key.read_bytes(), cert.read_bytes()


def der(work, what, text):
    path = work / "one.pem"
    path.write_bytes(text)
    return openssl(what, "-in", path, "-outform", "DER")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("client")
    parser.add_argument("--count", type=int, default=5000)
    options = parser.parse_args()
    rng = random.Random(1)
    client = subprocess.Popen(
        [options.client], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )

    def ask(key, cert, room=8192):
        head = struct.pack("<III", len(key), len(cert), room)
        client.stdin.write(head + key + cert)
        client.stdin.flush()
        problem, text = client.stdout.readline().decode().rstrip("\n").split(" ")
        return int(problem), bytes.fromhex(text)

    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        key, cert = pair(work, "one")
        other_key, other = pair(work, "two")
        rsa_key, rsa = pair(work, "three", ("rsa", "rsa_keygen_bits:2048"))
        seed, one, two = (
            der(work, "pkey", key)[-32:],
            der(work, "x509", cert),
            der(work, "x509", other),
        )

    def chain(*certs):
        return seed + b"".join(len(c).to_bytes(3, "big") + c for c in certs)

    right = (0, chain(one))
    assert ask(key, cert) == right
    assert ask(key, cert + other) == (0, chain(one, two))
    assert ask(cert + key, key + cert) == right
    assert ask(b"text\n" + key, b"subject: one\n" + cert + b"\nmore") == right
    assert ask(key.replace(b"\n", b"\r\n"), cert.replace(b"\n", b"\r\n")) == right
    assert ask(key.rstrip(), cert.rstrip()) == right
    assert ask(b"", cert) == ask(cert, cert) == (NO_KEY, b"")
    assert ask(key, b"") == ask(key, key) == (NO_CERT, b"")
    assert ask(key, cert[:200]) == (NO_CERT, b"")
    assert ask(rsa_key, rsa)[0] in (NO_KEY, OTHER_KEY)
    assert ask(other_key, cert) == ask(key, rsa) == (NOT_OURS, b"")
    assert ask(key, other + cert) == (NOT_OURS, b"")
    assert ask(key, cert + other * 40)[0] == TOO_LONG
    long = chain(one, two, two)
    assert ask(key, cert + 2 * other, len(long)) == (0, long)
    assert ask(key, cert + 2 * other, len(long) - 1)[1] == b""
    assert ask(key, cert, 100) == (TOO_LONG, b"")
    good = 0
    for _ in range(options.count):
        texts = [bytearray(key), bytearray(cert + other)]
        for _ in range(rng.choice([1, 1, 2, 5])):
            text = rng.choice(texts)
            at = rng.randrange(len(text))
            if rng.random() < 0.7:
                text[at] = rng.choice(b"-= \n+/Az09\x00\xff" + bytes([text[at] ^ 1]))
            else:
                del text[at : at + rng.choice([1, 4, 65])]
        problem, made = ask(*map(bytes, texts))
        good += problem == 0
        assert problem == 0 or made == b""
        assert problem or made[:32] == seed and len(made) > 35
    client.stdin.close()
    assert client.wait() == 0
    print(f"{options.count} damaged files, {options.count - good} refused")


if __name__ == "__main__":
    main()
