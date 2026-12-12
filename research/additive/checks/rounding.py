"""Exhaust the two endpoint-rounding arguments on small integer sets.

This uses small artificial cutoffs. The asymptotic existence of the
frequent candidates and their counting bounds are separate arguments.
"""

from itertools import combinations_with_replacement


def endpoints(A, t, T):
    chunks = {}
    for a in A:
        key = (a % t, (a // t) // (T // 2))
        chunks.setdefault(key, []).append(a)
    return {a: (min(group), max(group)) for group in chunks.values() for a in group}


def round_word(word, limits, t, T, reserve):
    lower = [limits[a][0] for a in word]
    upper = [limits[a][1] for a in word]
    total = sum(word)
    # A reserve permits rounding upwards. Otherwise use the slack in length.
    if reserve:
        rounded = lower.copy()
        for i, a in enumerate(upper):
            if sum(rounded) >= total:
                break
            rounded[i] = a
    else:
        rounded = upper.copy()
        for i, a in enumerate(lower):
            if sum(rounded) <= total:
                break
            rounded[i] = a
    error = sum(rounded) - total
    assert error % t == 0 and abs(error) <= T*t//2
    copies = reserve - error//t
    assert copies >= 0
    answer = rounded + [t]*copies
    assert sum(answer) == total + reserve*t
    assert len(answer) <= len(word) + (reserve or T//2)
    return error


def main():
    count = up = down = 0
    for mask in range(1, 1 << 8):
        A = [0] + [i+1 for i in range(8) if mask & (1 << i)]
        for t in A[1:]:
            for T in (4, 7, 8):
                limits = endpoints(A, t, T)
                for word in combinations_with_replacement(A[1:], 3):
                    up += round_word(word, limits, t, T, T) > 0
                    down += round_word(word, limits, t, T, 0) < 0
                    count += 2
    assert up and down
    print(count, "roundings,", up, "strictly up,", down, "strictly down")


if __name__ == "__main__":
    main()
