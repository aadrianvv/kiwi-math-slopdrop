import hashlib, sys
expected={
    b"phase": (504, 64993, "52e3becc22b39e3e366ee80c38dd49f0cde8980c9613301e6f7d196c50801796"),
    b"sample": (96, 11352, "25d29eadfd982b1377eebe38f7e02e6038c562cdcf263e9ac83c0ec78e62d943"),
}
rows={k: [] for k in expected}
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
