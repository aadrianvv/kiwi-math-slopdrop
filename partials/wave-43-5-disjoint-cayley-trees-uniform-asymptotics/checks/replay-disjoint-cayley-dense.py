"""Exact small greedy/matrix-tree tests and rational drift checks via tree enumeration."""
import contextlib, io, random, runpy
from fractions import Fraction as F
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    base = runpy.run_path(str(Path(__file__).with_name('replay-disjoint-cayley-small.py')))
trees, det, tau = (base[x] for x in ('trees','det','tau_from_available'))
rng = random.Random(4305)
checks = 0
for n in range(3,8):
    E, ts = trees(n)
    full = (1 << len(E))-1
    for attempt in range(36):
        avail = full if attempt == 0 else full ^ rng.choice(ts)
        if attempt>18:
            avail &= ~rng.choice(ts)
        choices = [t for t in ts if (t&avail)==t]
        count = tau(n,E,avail)
        assert count==len(choices)
        if not count:
            continue
        def lap(mask):
            L=[[0]*n for _ in range(n)]
            for i,(u,v) in enumerate(E):
                if mask>>i&1:
                    L[u][u]+=1; L[v][v]+=1
                    L[u][v]-=1; L[v][u]-=1
            return L
        M=lap(avail)
        for i,(u,v) in enumerate(E):
            if not (avail>>i&1):
                continue
            p=F(sum(t>>i&1 for t in choices),count)
            # Effective resistance is the endpoint two-root forest count / tree count.
            minor=[[M[a][b] for b in range(n) if b not in (u,v)]
                   for a in range(n) if a not in (u,v)]
            assert p==F(det(minor),count)
            checks+=1
        assert F(count*n) <= F(2*avail.bit_count(),n-1)**(n-1)
print(checks,"exact edge marginal replays; greedy AM-GM bound also checked")
