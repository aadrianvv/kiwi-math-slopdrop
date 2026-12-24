"""Exact small-amalgam certificate. Python 3, standard library only.

A length-k row stores the restrictions obtained by omitting each of the
k points of an increasing list, in order. Rows at k=5 have binary entries;
bits are packed low-order first solely for printing.
"""
from itertools import combinations, product


def bits(mask):
    return tuple((mask >> i) & 1 for i in range(5))


def amalgams(rows):
    """All compatible (k+1)-lists of k-rows, returned as row indices."""
    k = len(rows[0])
    out = []
    stack = []

    def extend():
        i = len(stack)
        if i == k + 1:
            out.append(tuple(stack))
            return
        # Deleting i then j<i is deleting j then i-1.
        prefix = tuple(rows[r][i-1] for r in stack)
        for a, v in enumerate(rows):
            if v[:i] == prefix:
                stack.append(a)
                extend()
                stack.pop()

    extend()
    return out


def requests(rows):
    """Each required pair of row indices a,b in upper slots i,j."""
    k = len(rows[0])
    for i, j in combinations(range(k+1), 2):
        for a, b in product(range(len(rows)), repeat=2):
            if rows[a][j-1] != rows[b][i]:
                continue
            if j == i+1 and a == b:
                continue
            yield i, j, a, b


def witnesses(profiles, req):
    i, j, a, b = req
    return [r for r, v in enumerate(profiles)
            if (v[i] == a and v[j] == b)
            or (j == i+1 and v[i] == b and v[j] == a)]


def covers(traces):
    # Deletion from a four-orbit always yields the unique triple orbit.
    for i, j in combinations(range(5), 2):
        pairs = {(v[i], v[j]) for v in traces}
        if j > i+1:
            if len(pairs) < 4:
                return False
        elif not ((0, 1) in pairs or (1, 0) in pairs):
            return False
    return True


def test(masks):
    fives = [bits(x) for x in masks]
    if not covers(fives):
        return 0
    sixes = amalgams(fives)
    forced = {}
    for req in requests(fives):
        hits = witnesses(sixes, req)
        if not hits:
            return 1
        if len(hits) == 1:
            forced.setdefault(hits[0], req)
    # This step uses that distinct deletion profiles now exhaust the
    # available quintuple orbits, so equality of profiles gives equality
    # of actual ordered quintuple orbits.
    if len(masks) != 6:
        raise ValueError(("ambiguous quintuple profiles", masks))
    sevens = amalgams(sixes)
    for req in requests(sixes):
        i, j, a, b = req
        if j == i+1 or a not in forced or b not in forced:
            continue
        if not witnesses(sevens, req):
            print("masks:", masks, "compatible:", len(sixes), len(sevens))
            print("forced:", forced[a], "->", sixes[a], "and",
                  forced[b], "->", sixes[b])
            print("missing:", req)
            return 2
    raise ValueError(("no obstruction found", masks))


def main():
    for size in range(1, 7):
        counts = [0, 0, 0]
        for tail in combinations(range(1, 32), size-1):
            counts[test((0,) + tail)] += 1
        print("size:", size, "initial, pass-five, pass-six:",
              sum(counts), sum(counts[1:]), counts[2])


if __name__ == "__main__":
    main()
