"""Replay the local timer in timer.md. Run with Python 3."""
from itertools import product


def step(states, digits, depth):
    """Integers 0 through 4 stand for C(0) through C(4)."""
    def finished(i):
        return states[i] == ("D" if i < depth else 0)

    new = list(states)
    for i, state in enumerate(states):
        if state == "idle":
            if 0 < i <= depth and states[i - 1] in (0, "S"):
                new[i] = digits[i]
        elif finished(i):
            new[i] = "idle" if i else digits[i]
        elif state == 0:
            new[i] = "W1"
        elif isinstance(state, int):
            new[i] = state - 1
        elif state == "S":
            new[i] = "W2"
        elif finished(i + 1):
            new[i] = "S" if state == "W1" else "D"
    return tuple(new)


def replay(b, depth, digits):
    expected = 1 + digits[depth]
    for a in reversed(digits[:depth]):
        expected = 2 * expected + 3 + a
    states = start = (digits[0],) + ("idle",) * (b - 1)
    for t in range(1, expected + 1):
        states = step(states, digits, depth)
        assert (states[0] == start[0]) == (t == expected)
    assert states == start
    return expected


if __name__ == "__main__":
    b = 5
    union = set()
    for h in range(b):
        periods = {replay(b, h, digits + (0,) * (b - h - 1))
                   for digits in product(range(5), repeat=h + 1)}
        assert periods == set(range(4 * 2**h - 3, 12 * 2**h - 6))
        union.update(periods)
        print(f"Depth {h}: periods {min(periods)} through {max(periods)}")
    assert union == set(range(1, 12 * 2**(b - 1) - 6))
