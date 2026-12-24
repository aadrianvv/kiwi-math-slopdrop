# Diagnostic for the directed-pin crossing rule

This executable check tests the local Boolean calculation in [§5 of the directed ordered-graph proof](csp-ordered-graph-directed.md); it is not a hypothesis or a proof of the arbitrary-arity theorem.

An increasing strict triple has three edge bits, with masks 1,2,4. For each putative swapped coordinate e and all ordered pairs F,G of nonempty subsets of the eight bit words, apply these necessary local conditions:

* For each of the nine partial assignments on the two outside bits, any singleton intersection of the resulting e lists demands that symmetric pin. In the mask P, bit 1 means the symmetric zero pin is available, bit 2 the symmetric one pin.
* Under each such assignment and optionally each available symmetric e pin, if both fibres remain nonempty, each individual surviving bit has identical lists on the two sides (no reader in either polarity).

This is a local overapproximation, not a realization claim about one common template. Check equality of the whole two-bit outside projections, including after a common available pin with both fibres nonempty. For P other than 3 test all eight choices of retained mask U on each accepted transition. Mode 0 ignores a forgotten coordinate, 1 flips, 2 sets zero, 3 sets one. The second assertion checks transfer for every retained word. The final search chains these projected transitions with no coordinate repeated (so length at most three); it checks membership at every reached state and identical final words for paths starting with the same word, crossing the same coordinate set and using the same coordinate-wise modes. The key uses separated base-4 digits indexed by e. The grouping is reset for each U.

Output columns: P, then accepted adjacent fibre triples (e,F,G), tested projected input words counting U and transition, distinct nonempty reached states (source fibre and word, current fibre and word, crossing mask, mode key), and unordered same-input/log pairs of such states. The last three counts for P=3 are zero by design; that case uses the earlier named theorem, not the update table.

```python
from collections import defaultdict
B=range(8)
bits=[[x for x in B if (F>>x)&1] for F in range(256)]
proj=[[sum(1<<y for y in {x&u for x in b}) for u in B] for b in bits]
E=(1,2,4)
L={e:[sum(1<<y for y in {int(bool(x&e)) for x in b}) for b in bits] for e in E}
def restrict(m,a): return sum(1<<x for x in B if x&m==a)
def update(x,e,m):
    return (x,x^e,x&~e,x|e)[m]
def check(P):
    transitions=[defaultdict(set) for u in B]
    accepted=words=paths=pairs=0
    for e in E:
        outside=[restrict(m,a) for m in B if not (m&e)
                 for a in B if not (a&~m)]
        pins=[255]+[restrict(e,e*c) for c in (0,1) if P&(1<<c)]
        def valid(F,G):
            for S in outside:
                C=L[e][F&S]&L[e][G&S]
                if C in (1,2) and not C&P: return False
                for T in pins:
                    X,Y=F&S&T,G&S&T
                    if X and Y and any(L[d][X]!=L[d][Y] for d in E if d!=e):
                        return False
            return True
        for F in range(1,256):
            for G in range(1,256):
                if not valid(F,G): continue
                accepted+=1
                for T in pins:
                    X,Y=F&T,G&T
                    if X and Y: assert proj[X][7^e]==proj[Y][7^e]
                if P==3: continue
                C=L[e][F]&L[e][G]
                for U in B:
                    X,Y=proj[F][U],proj[G][U]
                    mode=0 if not (e&U) else 1 if not P or not C else P+1
                    transitions[U][X].add((e,Y,mode))
                    for x in bits[X]:
                        assert Y&(1<<update(x,e,mode))
                        words+=1
    if P!=3:
        for U in B:
            adj=transitions[U]
            seen=set()
            groups={}
            def visit(F,y,D,key):
                nonlocal paths,pairs
                state=(R,x,F,y,D,key)
                if state in seen:return
                seen.add(state)
                if D:
                    assert F&(1<<y)
                    paths+=1
                    old,cnt=groups.get((x,D,key),(y,0))
                    assert old==y
                    pairs+=cnt
                    groups[(x,D,key)]=(y,cnt+1)
                for e,G,m in adj.get(F,()):
                    if not D&e:visit(G,update(y,e,m),D|e,key+m*4**e)
            for R in adj:
                for x in bits[R]: visit(R,x,0,0)
    return accepted,words,paths,pairs
for P in range(4): print(P,check(P))
```

Observed output:
```
0 (765, 15069, 7931, 457562)
1 (1962, 40716, 66164, 59688435)
2 (1962, 40716, 66164, 59688435)
3 (1635, 0, 0, 0)
```
