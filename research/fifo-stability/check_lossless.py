"""Finite checks for LOSSLESS.md. Run with python3 -B check_lossless.py.

The oscillator simulation is event driven. Shutter service intervals are
programmed at the preceding anchors, based only on observed probe-clock edges.
There is no advance reservation of future main batches. Regular Boolean logic
and choices of updates are evaluated directly. The programming ports and
clock comparison are checked separately. This is not a halting decision test.
"""
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import count, product
from math import lcm

P, T = 512, 2048
D0 = 16*P
E, B, DELTA = T//128, T//512, T//64


def choices(r):
    return sorted((r, 64, 192) if r < 256 else (r, 320, 448))


def circuits():
    # In this check w=4 ticks, q=1, period 1024 ticks. All differences integral.
    w, q, one = 4, 1, 1024
    for x, y in product(range(2), repeat=2):
        # OR: candidate x and blocking pulse y.
        assert max(w*x, -2*w + w*y + 2*w) == w*(x or y)
        # Inverter.
        arrival = -w//2 + x*w
        assert (max(0, arrival+3*w//2) if arrival < 0 else 0) == (1-x)*w
    pairs = 0
    for r in range(P):
        a, d, f = [x*one for x in choices(r)]
        for prev, now in product(range(3), repeat=2):
            free = [-(1 << 50)]*3
            for base, option in ((-one*P, prev), (0, now)):
                # Program option 0 = earliest; 1 = middle; 2 = latest.
                u, v = base+a-2*q, base+a-q
                hold1, hold2 = option == 1, option == 2
                arrival = u
                for k, (block, length) in enumerate((
                    (u+(-w//2 if hold1 else w//2), d-a+w//2),
                    (v+(-w//2 if hold2 else d-a+w//2), f-a+w//2)
                )):
                    for enter, duration, is_data in sorted(((arrival, q, True), (block, length, False))):
                        start = max(enter, free[k])
                        free[k] = start + duration
                        if is_data:
                            arrival = free[k]
                        else:
                            assert start == enter
                assert arrival == base + (a, d, f)[option]
                assert free[2] <= arrival
                free[2] = arrival+6*one+one//4
            pairs += 1
    print(pairs, "programming pairs checked")


def compare():
    cases = 0
    for a in range(2, 18):
        for b in range(2, a+1):
            for x in range(a+1):
                for y in range(b):
                    # Original X first at block zero, duplicate X' offset x.
                    neg = False
                    for k in range(0, lcm(a, b), a):
                        if sum((t-y) % b == 0 for t in range(k, k+a)) != 1:
                            neg = True
                            break
                    pos = False
                    for k in range(x, lcm(a+1, b), a+1):
                        if (k-y) % b == 0:
                            pos = k+a+1 == (k+b)+1
                            break
                    assert pos == (a == b) and neg == (a != b)
                    cases += 1
    print(cases, "clock comparisons checked")


def run(rounds, offset):
    h, serial = [], count()
    free = defaultdict(int)
    blockers = defaultdict(list)
    obs = Counter()
    prev = [False, False]
    edges = []
    gaps = 0
    traversals = 0
    waiting = 0
    # Finite controller state; separate full expected times below are diagnostics.
    Dmod = D0 % P
    residue = Dmod
    request = False
    stage = 0
    expected_time, expected_side = D0, 0
    stable = D0
    starts = {0: (0, D0)}
    stop = None

    def emit(t, kind, side=0):
        heappush(h, (t, next(serial), kind, side))

    def visit(t, station, duration):
        start = max(t, free[station])
        free[station] = start + duration
        return free[station]

    def plan(c):
        # Interval tables per cycle, grouping stations with the same start.
        grouped = defaultdict(list)
        for r in range(P):
            park = (64, 192) if r < P//2 else (320, 448)
            x = next(x for x in park if min((x-residue) % P, (residue-x) % P) >= 64)
            if request and r == residue:
                x = r
            grouped[x].append(r)
        for x, ids in grouped.items():
            t = (c*P+x)*T-T//4
            blockers[c].append((t, t+6*T+T//4, ids))

    def shutter(t):
        nonlocal traversals, waiting
        old, last = t, -1
        traversals += 1
        # A traversal can encounter a group already in progress, then
        # possibly a group across the next cycle boundary.
        while True:
            active = []
            c = t // (P*T)
            for i in (c-1, c, c+1):
                for lo, hi, ids in blockers.get(i, ()):
                    if lo <= t < hi and ids[-1] > last:
                        first = next(r for r in ids if r > last)
                        active.append((first, hi))
            if not active:
                break
            last, t = min(active)
        waiting = max(waiting, t-old)
        assert t-old < 13*T
        return t

    def edge(j, side):
        nonlocal residue, request, Dmod, stage, expected_time, expected_side
        nonlocal stable, gaps, stop
        assert (j, side) == (expected_time, expected_side)
        assert j % P == residue
        edges.append(j)
        gap = 6 if request else 0
        if request:
            assert stage == 0
            assert (j % 2) != (1-side)
            stage = 1
            gaps += 1
            duration = stable
        elif stage == 1:
            stage = 2
            duration = stable + 3
            Dmod = (Dmod+3) % P
        elif stage == 2:
            stage = 0
            stable += 4
            duration = stable
            Dmod = (Dmod+1) % P
        else:
            duration = stable
        expected_side = 1-side
        expected_time = j+gap+duration
        starts[(j+gap)*T] = (expected_side, duration)
        residue = (residue+gap+Dmod) % P
        request = stage == 0 and residue % 2 != side and (len(edges)+offset) % 7 != 0
        if len(edges) == rounds:
            stop = (j+gap+1)*T

    # Simulate initial high batch, starter and then one new slot at a time.
    free['main', 0] = T*D0
    for k in range(1, D0//2+1):
        emit(k*T//2, 'second', 1)
    emit(0, 'slot')
    while h:
        t, _, kind, i = heappop(h)
        if stop is not None and t >= stop:
            break
        j = t//T
        if kind == 'slot':
            if j >= P and j % P == 0:
                plan(j//P+1)
            emit(t+T//4, 'raw', j % 2)
            for side in range(2):
                emit(t+T//2, 'probe', side)
                emit(t+E+B//2, 'clock', side)
            emit(t+T, 'slot')
        elif kind == 'raw':
            emit(shutter(t), 'A', i)
        elif kind == 'A':
            emit(visit(t, ('A', i), DELTA), 'first', i)
        elif kind == 'first':
            emit(visit(t, ('main', i), 0), 'middle', i)
        elif kind == 'middle':
            emit(shutter(t), 'B', i)
        elif kind == 'B':
            emit(visit(t, ('B', i), DELTA), 'second', i)
        elif kind == 'second':
            emit(visit(t, ('main', 1-i), 0), 'last', i)
        elif kind == 'last':
            emit(shutter(t), 'high', i)
        elif kind == 'high':
            obs[t, i] += 1
            visit(t, ('main', i), T)
        elif kind == 'probe':
            emit(visit(t, ('main', i), 0), 'smooth', i)
        elif kind == 'smooth':
            emit(visit(t, ('F', i), E), 'block', i)
        elif kind == 'block':
            assert visit(t, ('G', i), B) == t+B
        elif kind == 'clock':
            late = visit(t, ('G', i), B//4) - t - B//4
            assert late in (0, B//2)
            if late and not prev[i]:
                edge(j, i)
            prev[i] = bool(late)
        else:
            raise AssertionError(kind)
    assert obs == Counter({(s, side): d for s, (side, d) in starts.items() if s})
    assert len(edges) == rounds and gaps
    print(rounds, "markers;", gaps, "increments;", traversals, "traversals;",
          "longest shutter wait", waiting/T)


if __name__ == '__main__':
    circuits()
    compare()
    run(18, 0)
    run(23, 2)

