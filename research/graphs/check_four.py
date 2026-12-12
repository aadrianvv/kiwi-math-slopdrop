"""Finite supplement for m=4 and k=5. Python 3.10+, standard library."""
from itertools import combinations_with_replacement


def representatives(a, b, c, d):
    """Hall's condition for four sets stored as eight-bit masks."""
    if not (a and b and c and d):
        return False
    if (a | b | c | d).bit_count() < 4:
        return False
    pairs = (a | b, a | c, a | d, b | c, b | d, c | d)
    if any(p.bit_count() < 2 for p in pairs):
        return False
    triples = (a | b | c, a | b | d, a | c | d, b | c | d)
    return all(t.bit_count() >= 3 for t in triples)


def cycle(v, a, b, c):
    """Choose one of three cyclic orders up to reversal and four distinct columns."""
    for x, y, z in ((a, b, c), (a, c, b), (b, a, c)):
        if representatives(v & x, x & y, y & z, z & v):
            return True
    return False


def classified(v, rows):
    first = rows[0]
    if first.bit_count() == 4 and all(x in (first, 255 ^ first) for x in rows):
        return True
    if v != 31:  # V strictly contains alpha
        return False
    for bit in (1, 2, 4, 8, 16):
        p = 224 | bit  # beta plus one element of alpha
        if rows.count(p) >= 2 and all(x == p or x <= 31 for x in rows):
            return True
    return False


def check(v):
    choices = [x for x in range(256) if x.bit_count() >= 4]
    bad = {t for t in combinations_with_replacement(choices, 3) if not cycle(v, *t)}
    count = 0
    for a, b, c in bad:
        for d in choices:
            if d < c or (a, b, d) not in bad or (a, c, d) not in bad or (b, c, d) not in bad:
                continue
            count += 1
            if not classified(v, (a, b, c, d)):
                raise AssertionError((v, a, b, c, d))
    print(f"|V|={v.bit_count()}   triples={len(bad)}   quadruples={count}")


for degree in range(5, 9):
    check((1 << degree) - 1)
