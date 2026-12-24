import hashlib, sys
expected = {
    b"fourier-dft": (42, 5097, "ff53833814aeae1ea3156b1793425b18dd5caf9ab2e06c7d8a9fc99dc7e88e2a"),
    b"table-10": (40, 354, "65d9c0019ae2b7e9cf3f52e24f2b357984b0cc9cee6e5566087770165cca6c42"),
}
rows = {kind: [] for kind in expected}
for row in sys.stdin.buffer:
    kind, sep, payload = row.partition(b":")
    if sep and kind in rows:
        rows[kind].append(payload)
    else:
        sys.stdout.buffer.write(row)
for kind, chunks in rows.items():
    data = b"".join(chunks)
    actual = (len(chunks), len(data), hashlib.sha256(data).hexdigest())
    print(kind.decode(), *actual)
    assert actual == expected[kind], (kind, actual, expected[kind])
