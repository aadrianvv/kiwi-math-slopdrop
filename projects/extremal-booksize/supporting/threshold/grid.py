"""Exact certificate of the sharp quadratic bound for the grid program."""
from itertools import combinations, product
from pathlib import Path
import json


def evaluate(x, branch):
    a, b, c, u, v, t = x[:6]
    R, z = (a, b, c), (u, v, -u-v)
    W = [x[k:k+3] for k in (6, 9, 12)]  # indexed first by partition
    forms = [b-a, c-b, a-u, u-v, t, u+2*v-t]
    forms += [r-y+s*e for y, row in zip(z, W)
              for r, e in zip(R, row) for s in (-1, 1)]
    forms += [R[i]+R[j]-2*u-2*t-sum(w[i]+w[j] for w in W)
              for i, j in ((0, 1), (1, 2), (2, 0))]
    forms += [t-c+u]
    i, j, p, q = branch
    forms += [w[k]-w[l] for w, k in zip(W[1:], (i, j))
              for l in range(3) if l != k]
    r, s = (i, j) if i != j else (i, (i+1) % 3)
    forms += [sg*(w[r]+w[s]) for w, sg in zip(W[1:], (p, q))]
    losses = [(c-y)*(a+b-2*y)-(a-y)*(b-y)+i*j+i*k+j*k
              for y, (i, j, k) in zip(z, W)]
    target = 2*((a+b)**2+c*c-c*(a+b))-6*u*u-2*t*t+sum(losses)
    return forms, losses, target


def check(cert, x, forms, losses, target):
    if len(cert) == 3:
        split, left, right = cert
        assert len(split) == 15
        value = sum(a*b for a, b in zip(x, split))
        return (check(left, x, forms+[-value], losses, target)
                + check(right, x, forms+[value], losses, target))
    denominator, terms = cert
    assert denominator > 0
    total = 0
    for coefficient, *indices in terms:
        assert coefficient > 0
        if len(indices) == 1:
            val = losses[indices[0]]
        elif len(indices) == 2:
            val = forms[indices[0]]*forms[indices[1]]
        else:
            assert len(indices) == 15
            val = sum(a*b for a, b in zip(indices, x))**2
        total += coefficient*val
    assert total == denominator*target
    return 1


def integral(obj):
    return type(obj) is int or (type(obj) is list and all(map(integral, obj)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    data = json.loads(Path(__file__).with_name("grid.json").read_text())
    assert integral(data) and len(data) == 36
    leaves = 0
    branches = product(range(3), range(3), (-1, 1), (-1, 1))
    for branch, cert in zip(branches, data):
        # e_i and e_i+e_j, with e_15=0
        for i, j in combinations(range(16), 2):
            x = tuple(int(k in (i, j)) for k in range(15))
            count = check(cert, x, *evaluate(x, branch))
        leaves += count
    print(f"Verified all {leaves} grid identities with integer arithmetic.")
