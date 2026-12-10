"""SANITY-ONLY check for Audit B10: exact verification of the sufficient condition of
Tsuchiya, arXiv:1501.02138v3, Proposition 2.7 (equivalently the 'negative witness dominates all
positive inward samples' criterion used in PROOF.md) for every odd gap d-r, 1<=r<=d-2.

C^d_{r,i} = [z^r] prod_{j=0}^{d-1} (z+i-j).  For y = i-(d-1) this is [z^r] A_d(y+z),
A_d(x) = x(x+1)...(x+d-1).  We sweep y = 0,-1,-2,... computing the full coefficient vector of
A_d(y+z) in z by one multiplication and one exact division per step (O(d) big-integer ops).
Usage: python3 b10_check.py d1 d2 ...   (or a range a-b)."""
import sys, time, os
EVEN = os.environ.get('EVEN') == '1'   # negative control: also test even gaps

def check(d):
    # coefficients of A_d(z) (y = 0): rising factorial z(z+1)...(z+d-1)
    c = [1]
    for j in range(d):
        c = [0] + c
        for t in range(len(c) - 1):
            c[t] += j * c[t + 1]
    lo = -((d - 1) // 2)              # y-range of N_{r,d}: ceil((1-d)/2) .. -1  (i = ceil((d-1)/2) .. d-2)
    cols = {0: c}
    cur = c
    for y in range(0, lo, -1):
        # A_d(y-1+z) = A_d(y+z) * (z+y-1) / (z+y+d-1)
        a, b = y - 1, y + d - 1
        m = [0] * (len(cur) + 1)
        for t, v in enumerate(cur):
            m[t] += a * v
            m[t + 1] += v
        # divide m by (z + b): synthetic division from the top
        q = [0] * len(cur)
        carry = 0
        for t in range(len(m) - 1, 0, -1):
            q[t - 1] = m[t] - carry
            carry = b * q[t - 1]
        assert m[0] == carry, "inexact division"
        cur = q
        cols[y - 1] = cur
    bad = []
    for r in range(1, d - 1):
        if ((d - r) % 2 == 0) != EVEN:
            continue
        vals = {y: cols[y][r] for y in range(lo, 1)}
        t0 = 1
        while t0 - 1 >= lo + 1 and vals[t0 - 1] >= vals[t0 - 2]:
            t0 -= 1
        # vals increasing on [t0-1 .. 0] steps i.e. vals[y] >= vals[y-1] for y in [t0, 0]
        ok = False
        mn, mabs = None, 0
        for t in range(lo + 1, 1):
            v = vals[t - 1]
            mn = v if mn is None else min(mn, v)
            mabs = max(mabs, abs(v))
            if t >= t0 and mn == -mabs:
                ok = True
                break
        if not ok:
            bad.append(r)
    return bad

if __name__ == "__main__":
    ds = []
    for a in sys.argv[1:]:
        if '-' in a:
            x, y = map(int, a.split('-')); ds += list(range(x, y + 1))
        else:
            ds.append(int(a))
    t0 = time.time()
    allbad = {}
    for d in ds:
        b = check(d)
        if b:
            allbad[d] = b
    print(f"checked d in {ds[0]}..{ds[-1]} ({len(ds)} values): failures {allbad if allbad else 'none'}  [{time.time()-t0:.1f}s]")
