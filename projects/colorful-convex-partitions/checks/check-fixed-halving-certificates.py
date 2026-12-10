"""Check the already-found 3D weighted bisectors, without searching for them."""
from ast import literal_eval
from pathlib import Path
from re import fullmatch
from runpy import run_path
here = Path(__file__).resolve().parent
code = run_path(str(here / 'colorful-check-weighted-halving-2026-12-05.py'))
rows = {}
for line in (here / 'colorful-check-weighted-halving-2026-12-05.log').read_text().splitlines():
    m = fullmatch(r'8 (\([^()]+\)) (\([^()]+\)|None) (\d+)', line)
    if m is None:
        continue
    counts, direction, boxcount = m.groups()
    row = literal_eval(counts)
    assert row not in rows
    rows[row] = (literal_eval(direction), int(boxcount))
assert set(rows) == set(code['profiles'](8))
assert [c for c,(v,_) in rows.items() if v is None] == [(16,6,5,5)]
verified = 0
for c,(v, expected) in rows.items():
    if v is None:
        continue
    assert sum(v) == 0 and max(map(abs, v)) <= 6 and any(v)
    seen = 0
    for box in code['badboxes'](c,8):
        assert not code['intersects'](v,box), (c,v,box)
        seen += 1
    assert seen == expected
    verified += 1
assert verified == 15
print('Fifteen exact weighted-bisection directions verified.')
