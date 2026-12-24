from fractions import Fraction as F
from math import factorial, comb, prod
from functools import cache
from itertools import combinations, product
from collections import defaultdict

n = 10
edges = list(combinations(range(4), 2))
types = ((4,0,0), (3,1,0), (2,2,0), (2,1,1))
targets = [((a,b,c,c,b,a), tuple(sorted((a,b,c), reverse=True)))
           for a in range(5) for b in range(5-a) for c in [4-a-b]]

@cache
def contractions(q):
    # q_i is the number of second-frame-vector slots in tensor i.
    if sum(q) % 2:
        return {}
    if sum(q) > 8:
        return contractions(tuple(sorted(4-x for x in q)))
    slots = [i for i,d in enumerate(q) for _ in range(d)]
    den_v = prod(n-1+2*i for i in range(len(slots)//2))
    out = defaultdict(F)

    def finish(fixed, sign):
        u = [4]*4
        for edge, p in zip(edges, fixed):
            for i in edge:
                u[i] -= p
        den = den_v * prod(n+2*i for i in range(sum(u)//2))
        num = sign * prod(map(factorial, u))
        for counts, typ in targets:
            rest = [a-b for a,b in zip(counts, fixed)]
            if min(rest) >= 0:
                out[typ] += F(num, den*prod(map(factorial, rest)))

    def rec(v, fixed, sign):
        if not v:
            finish(fixed, sign)
            return
        i = v[0]
        for j in range(1, len(v)):
            w = v[1:j]+v[j+1:]
            h = v[j]
            # In the projector delta - u*u: the -u*u term.
            rec(w, fixed, -sign)
            # The delta term within a tensor vanishes by trace-freeness.
            if i != h:
                p = edges.index((min(i,h),max(i,h)))
                new = list(fixed); new[p] += 1
                rec(w, tuple(new), sign)

    rec(slots, (0,)*6, 1)
    return out

def combine(out, new, c):
    for k in types:
        out[k] += c*new.get(k, 0)

def sc(c, p):
    return {k:c*v for k,v in p.items() if c*v}
def plus(*pp):
    out=defaultdict(F)
    for p in pp:
        for k,v in p.items(): out[k]+=v
    return {k:v for k,v in out.items() if v}
def mult(p,q):
    out=defaultdict(F)
    for i,a in p.items():
        for j,b in q.items():
            out[tuple(u+v for u,v in zip(i,j))]+=a*b
    return {k:v for k,v in out.items() if v}
def sq(p):
    return mult(p,p)
def eval_pol(p):
    out=defaultdict(F)
    for ex,c in p.items():
        q=tuple(i for i,m in enumerate(ex) for _ in range(m))
        assert len(q)==4
        combine(out, contractions(q), c)
    return out

a,b,c,d,e=({tuple(int(i==j) for i in range(5)):F(1)} for j in range(5))
M=sc(F(3,8),plus(a,sc(2,c),e))
V2=plus(sc(F(1,4),sq(plus(a,sc(-1,e)))),sq(plus(b,d)))
V4=plus(sc(F(1,64),sq(plus(a,e,sc(-6,c)))),
        sc(F(1,4),sq(plus(b,sc(-1,d)))))
Q=plus(sq(M),sc(F(-3,2),V2),sc(F(-15,2),V4))
pure=eval_pol(plus(sc(F(11,4),sq(Q)),sc(-132,mult(sq(M),Q)),
                   sc(572,sq(sq(M))),sc(F(-143,2),sq(sq(a)))))
pure[types[0]]-=F(605,4)*F(24,prod(n+2*i for i in range(4)))**2

def ggn(l):
    p,q=[F(1)],[F(0),F(8)]
    for j in range(1,l):
        u=[F(0)]*(j+2)
        for i,x in enumerate(q): u[i+1]+=F(2*(j+4),j+1)*x
        for i,x in enumerate(p): u[i]-=F(j+7,j+1)*x
        p,q=q,u
    return [x/sum(q) for x in q]

def beta(i,j):
    if i%2: return F(0)
    m=i//2
    return F(prod(2*s+1 for s in range(m))*prod(n-1+2*s for s in range(j)),
             prod(n+2*s for s in range(m+j)))

def hyp(l):
    P=ggn(l)
    dim=comb(n+l-1,l)-comb(n+l-3,l-2)
    out=defaultdict(F)
    for i,h in product(range(5),repeat=2):
        v=i+h
        if v%2: continue
        coeff=sum(c*beta(8-v+j,v//2) for j,c in enumerate(P))
        combine(out, contractions(tuple(sorted([0,0,i,h]))),
                dim*comb(4,i)*comb(4,h)*coeff)
    return out

six,eight = hyp(6),hyp(8)
assert tuple(pure[k] for k in types)==(
    F(1697,275968000),F(827,8008000),F(6717,64064000),F(51,16016000))
assert tuple(six[k] for k in types)==(
    F(-1,42688800),F(1,203280),F(-1,254100),F(1,36300))
assert tuple(eight[k] for k in types)==(
    F(661,2927232000),F(149,45738000),F(57,13552000),F(-9,3388000))
eff=pure.copy()
combine(eff,six,-F(16,13)*F(3,2)**2)
combine(eff,eight,-F(125,39)*F(441,250)**2)
wanted=(F(1983,500500000),F(894,15640625),
        F(4617,62562500),F(-729,15640625))
assert tuple(eff[k] for k in types)==wanted
assert wanted[0]>0 and wanted[1]>=0 and wanted[2]>abs(wanted[3])
print(*(str(x) for x in wanted))

