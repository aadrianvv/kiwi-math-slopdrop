#!/usr/bin/env python3
"""Replay conditional transfer identities.  Python 3, standard library only.

This check uses the actual lower-vertex multiplicities, not integrals rounded
to floating point. Coordinates are integers in (0,1000); omitting the common
denominator scales all transfer entries by one positive factor. This is a
check of the integrand, not an enumeration of linear extensions.
"""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def sign(x):
    return int(x > 0) - int(x < 0)


def make_step(kind, args):
    # Controls 0,1 are boundaries; pair i has indices 2*i,2*i+1.
    J = [0, 1]
    for i in sorted(set(map(abs, args))):
        J += [2*i, 2*i+1]

    def test(I):
        b, c = I[0], I[1]
        if kind == "clause":
            return (b-c)**2 * int(any(I[2*abs(j) + int(j > 0)] for j in args))
        i = 2*args[0]
        return (I[i]-I[i+1]) * {
            "low": b*c, "high": (1-b)*(1-c), "sign": (b-c)**2
        }[kind]

    # Boolean Möbius inversion computes multilinear coefficients from scratch.
    subsets = [tuple(j for d, j in enumerate(J) if mask >> d & 1)
               for mask in range(1 << len(J))]
    coeff = [test({j: int(j in S) for j in J}) for S in subsets]
    for d in range(len(J)):
        for mask in range(len(coeff)):
            if mask >> d & 1:
                coeff[mask] -= coeff[mask ^ (1 << d)]
    M = 1 + max(map(abs, coeff))
    lower = []
    for i, j in product(range(2), repeat=2):
        for S, a in zip(subsets, coeff):
            count = M + (-1)**(i+j)*a
            assert count > 0
            lower.append((i, j, S, count))
    return J, test, lower


def transfer(step, u, v, X):
    J, test, lower = step
    def entry(a, b):
        return prod(min([u[i ^ a], v[j ^ b]] + [X[r] for r in S])**n
                    for i, j, S, n in lower)
    A, B, C, D = (entry(a, b) for a, b in product(range(2), repeat=2))
    assert A == D and B == C

    # Integrate the test directly over consecutive coordinate gaps.
    endpoints = sorted(set(u+v+tuple(X[r] for r in J)))
    ratio = Fraction(1)
    for left, right in zip(endpoints, endpoints[1:]):
        if max(u[0], v[0]) <= left and right <= min(u[1], v[1]):
            g = test({r: int(X[r] > left) for r in J})
            ratio *= Fraction(right, left)**(2*g)
    assert A*ratio.denominator == B*ratio.numerator
    return A, B, C, D


def inspect(n, clauses, steps, bounds, pairs, states):
    AB = {}
    raw_sum = signed_sum = 0
    common = None
    for bits in product(range(2), repeat=n):
        X = list(bounds)
        for bit, (small, big) in zip(bits, pairs):
            X += [small, big] if bit else [big, small]
        l, r = states[-1][1], states[-1][0]
        delta = l-r
        for t in reversed(range(len(steps))):
            A, B, C, D = transfer(steps[t], states[t], states[t+1], X)
            assert AB.setdefault(t, A*B) == A*B
            l, r = A*l+B*r, C*l+D*r
            delta *= A-B
        assert l-r == delta

        # The two one-vertex deletions, with their actual initial weights.
        s, h = states[0]
        difference = (h*l+s*r)-(s*l+h*r)
        assert difference == (h-s)*delta
        ok = all(any(bits[abs(j)-1] == (j > 0) for j in C) for C in clauses)
        if ok:
            absolute = abs(difference)
            if common is None:
                common = absolute
            assert absolute == common
            assert difference == common * (-1)**bits[0]
            signed_sum += (-1)**bits[0]
        else:
            assert difference == 0
        raw_sum += difference
    assert raw_sum == signed_sum*(common or 0)
    return common


def main():
    rng = Random(20261213)
    formulas = [(), ((1,),), ((-1,),), ((1,), (-1,)), ((1,-1),),
                ((1,1,-1),), ((1,2),), ((-1,-2),), ((-1,2,3),),
                ((1,2),(-2,3),(-3,-1)), ((1,2),(-2,-3),(-3,1))]
    total = checks = 0
    for clauses in formulas:
        n = max([1] + [abs(j) for C in clauses for j in C])
        steps = [make_step(k, [i]) for i in range(1, n+1)
                 for k in ("low", "high")]
        steps += [make_step("clause", C) for C in clauses]
        steps += [make_step("sign", [1])]
        pairs = [(200+i, 800+i) for i in range(n)]
        states = [(100+i, 900+i) for i in range(1+len(steps))]
        examples = [((400,600), pairs, states), ((600,400), pairs, states),
                    ((400,600), [(450,801)]+pairs[1:], states),
                    ((400,600), [(201,520)]+pairs[1:], states),
                    ((400,600), pairs, states[:-1]+[(700,950)])]
        def random_pair():
            return tuple(sorted(rng.sample(range(1, 1000), 2)))
        for _ in range(12):
            examples.append((rng.sample(range(1, 1000), 2),
                             [random_pair() for _ in pairs],
                             [random_pair() for _ in states]))
        for i, e in enumerate(examples):
            common = inspect(n, clauses, steps, *e)
            if i < 2:
                assert common is None or common > 0
            if 2 <= i <= 4:
                assert not common
            total += 2**n
            checks += len(steps)*2**n
    print(len(formulas), "formulas;", total, "labelings;",
          checks, "exact transfer matrices checked.")


if __name__ == "__main__":
    main()

