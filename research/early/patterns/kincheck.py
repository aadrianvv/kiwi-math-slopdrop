"""Exact check of all union substitutions in Kinser's family, including repetitions."""
from itertools import product
import numpy as np

deficiency = np.array([
    [26, 13, 4, 1, 0, 0],
    [13, 8, 3, 1, 0, 0],
    [4, 3, 2, 1, 0, 0],
    [1, 1, 1, 0, 0, 0],
    [0]*6, [0]*6], dtype=np.int64)

def rank(mask):
    if mask & (mask >> 5):
        return 26
    return 26 - deficiency[(mask & 31).bit_count(), (mask >> 5).bit_count()]

H = np.array([rank(i) for i in range(1024)], dtype=np.int64)
assert H[0] == 0
for M in range(1024):
    for x, y in product([1 << i for i in range(10)], repeat=2):
        assert H[M] <= H[M | x]
        assert H[M | x] + H[M | y] >= H[M] + H[M | x | y]

# All sets of full rank have identical joint ranks with every other set.
masks = np.array([i for i in range(1024) if H[i] < 26] + [1023])
T, U = masks[:, None], masks[None, :]
cases = {}
for M in masks:
    sizes = ((M & 31).bit_count(), (M >> 5).bit_count())
    cases[tuple(sorted(sizes))] = M
for kind, B in cases.items():
    # Weight I(B;T|U) on T -> U. Diagonal weights are zero.
    D = H[B | U] + H[T | U] - H[U] - H[B | T | U]
    assert np.min(D) >= 0
    for i in range(len(masks)):
        D = np.minimum(D, D[:, i, None] + D[None, i, :])
    initial = H[B] + H[T] - H[B | T]
    minimum = 26
    for A in masks:
        final = H[A | T] + H[A | U] - H[A] - H[A | T | U]
        slack = D + final + H[A] + H[B] - H[A | B] - initial
        minimum = min(minimum, int(np.min(slack)))
    print(kind, minimum)
    assert minimum == 0
print("All union substitutions satisfy the Kinser inequalities.")
