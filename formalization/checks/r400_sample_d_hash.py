import hashlib, sys
prefix = b"sample-d:"
rows = []
for row in sys.stdin.buffer:
    if row.startswith(prefix):
        rows.append(row[len(prefix):])
    else:
        sys.stdout.buffer.write(row)
data = b"".join(rows)
actual = (len(rows), len(data), hashlib.sha256(data).hexdigest())
print("sample-d", *actual)
assert actual == (48, 7430, "8a406ac59ecb1af20ad5cfc9ffa46bf3fc1b89fc45029c2be6d0ab0c54796862"), actual
