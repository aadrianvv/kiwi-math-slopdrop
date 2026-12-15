"""Replay of the five- and six-phase JSQ examples, with exact fair-coin probabilities."""
from collections import defaultdict
from fractions import Fraction as F

SERVICES = (1, 5, 2, 2, 8)
GAPS = (3, 1, 2, 1, 3)


def serve(queue, time):
    while queue and time >= queue[0]:
        time -= queue[0]
        queue = queue[1:]
    return ((queue[0] - time,) + queue[1:]) if queue else ()


def next_law(law, phase):
    out = defaultdict(F)
    for pair, prob in law.items():
        eligible = [j for j in (0, 1) if len(pair[j]) <= len(pair[1-j])]
        for j in eligible:
            queues = list(pair)
            queues[j] += (SERVICES[phase],)
            key = tuple(sorted(serve(q, GAPS[phase]) for q in queues))
            out[key] += prob / len(eligible)
    assert sum(out.values()) == 1
    return dict(out)


def point(r):
    return {((), (r,) if r else ()): F(1)}


def cycle(law, first=0):
    counts = []
    for phase in range(first, len(SERVICES)):
        counts.append({len(a)+len(b) for a,b in law})
        law = next_law(law, phase)
    return law, counts


if __name__ == '__main__':
    initial = (6, 6, 5, 5, 5)
    for i, r in enumerate(initial):
        assert cycle(point(0), i)[0] == point(r)
    p = tuple(cycle(point(i))[0] for i in (5, 6, 7))
    P = [[law.get(((), (j,)), F(0)) for j in (5, 6, 7)] for law in p]
    assert P == [[F(1,4), F(5,8), F(1,8)], [0,1,0], [0,0,1]]
    assert cycle(point(6))[1] == [{1},{1},{2},{2},{3}]
    assert cycle(point(7))[1] == [{1},{1},{2},{3},{3}]
    absorb7 = {5: P[0][2]/(1-P[0][0]), 6:F(0)}
    limits = []
    for r in range(5):
        weight = F(0)
        for i,k in enumerate(initial):
            for state,prob in [(7,absorb7[k]), (6,1-absorb7[k])]:
                weight += prob * (cycle(point(state))[1][(i+r)%5] == {3}) / 5
        limits.append(weight)
    assert limits == [F(x,30) for x in (7,7,6,6,7)]
    print('Initial phase-0 residuals:', initial)
    print('Transition rows:', [[str(z) for z in row] for row in P])
    print('Limits for the three-customer event:', list(map(str, limits)))

    # Section 7: exact spot checks of the parametric six-phase formula.
    # The manuscript proves the table uniformly for 0 < d < H.
    for rho in (F(101,100), F(6,5), F(9,5), F(199,100)):
        H = 1000
        d = (rho-1)*H + 10*rho - 18
        assert 0 < d < H
        SERVICES, GAPS = (1,5,2,2,8+H,d), (3,1,2,1,3,H)
        assert sum(SERVICES)/sum(GAPS) == rho
        initial6 = (6,6,5,5,5,0)
        for i,k in enumerate(initial6):
            assert cycle(point(0),i)[0] == point(k)
        assert cycle(point(0))[0] == point(6)
        assert [cycle(point(k))[0] for k in (5,6,7)] == list(p)
        assert cycle(point(6))[1] == [{1},{1},{2},{2},{3},{1}]
        assert cycle(point(7))[1] == [{1},{1},{2},{3},{3},{1}]
        limits = []
        for r in range(6):
            weight = F(0)
            for i,k in enumerate(initial6):
                b = absorb7[6 if k == 0 else k]
                for state,prob in [(7,b), (6,1-b)]:
                    weight += prob * (cycle(point(state))[1][(i+r)%6] == {3}) / 6
            limits.append(weight)
        assert limits == [F(x,36) for x in (7,7,6,6,6,7)]
    print('Six-phase limits at all four tested loads:', list(map(str, limits)))
