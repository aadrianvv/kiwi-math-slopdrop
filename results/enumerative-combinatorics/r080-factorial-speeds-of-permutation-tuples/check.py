"""Small exact checks for d=4, r=3. The asymptotic proof is independent."""
from itertools import combinations, permutations, product


def forbidden_pairs(n):
    pairs = list(combinations(range(n), 2))
    basis = {"1010", "1011", "1001", "1101", "0101"}
    rows = [tuple(int(p[i] > p[j]) for i, j in pairs)
            for p in permutations(range(n))]
    ban = {tuple(map(int, s)) for s in basis}
    return sum(all(q not in ban for q in zip(*profile))
               for profile in product(rows, repeat=4))


def transitions(n):
    # Bits indicate inversions, low and high track one and two flips.
    pairs = list(combinations(range(n), 2))
    masks = [sum(1 << k for k, (i, j) in enumerate(pairs) if p[i] > p[j])
             for p in permutations(range(n))]
    states = {(0, 0, 0): 1}
    for _ in range(4):
        next_states = {}
        for (prev, low, high), count in states.items():
            for cur in masks:
                flips = prev ^ cur
                if flips & high:
                    continue
                key = (cur, low ^ flips, high | (low & flips))
                next_states[key] = next_states.get(key, 0) + count
        states = next_states
    return sum(states.values())


if __name__ == "__main__":
    for n in range(1, 5):
        a = forbidden_pairs(n)
        assert a == transitions(n)
        print(n, a)
