"""Generate and verify an exact spatially realizable bad weighted-zero allocation."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
import random
rng=random.Random(582951)
fs=[]
for i in range(8):
    fs.append(tuple(10000*(1 if i&b else -1)+rng.randint(-10,10) for b in (4,2,1))+
              ((600 if i in (1,4) else 0)+rng.randint(-9,9),))
def dot(p,q): return sum(a*b for a,b in zip(p,q))
def diff(p,q):return tuple(a-b for a,b in zip(p,q))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det4(a,b,c,d):return dot(cross(diff(a,b),diff(c,b)),diff(d,b))
def sample_pos(T):
    xyz=[]
    for b in (4,2,1):
        sb=[i&b for i in T]
        xyz.append(F(rng.randint(800,3100),1000)*(1 if sb[0] else -1) if min(sb)==max(sb) else F(rng.randint(-38,-12),1000))
    return xyz
def project(P,T):
    if len(T)==1:return tuple(P)
    a=[diff(fs[j],fs[T[0]]) for j in T[1:]]
    rhs=[dot(v,(*P,1)) for v in a]
    mat=[[dot(v[:3],u[:3]) for u in a] for v in a]
    if len(a)==1:coeff=[rhs[0]/mat[0][0]]
    else:
        d=mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]
        coeff=[(rhs[0]*mat[1][1]-rhs[1]*mat[0][1])/d,
               (mat[0][0]*rhs[1]-mat[1][0]*rhs[0])/d]
    return tuple(v-sum(c*a[i][j] for i,c in enumerate(coeff)) for j,v in enumerate(P))
spec=[]
def record(color,*restr):
    assert sum(w for j,w in restr)==1
    spec.append((color,restr))
for i in range(8):
    for k in range(3):record('A',(i,F(1)))
record('B',(0,F(1,2)),(4,F(1,2))) # Hall point
record('B',(0,F(1,10)),(4,F(1,10)),(1,F(4,5)))
path=[5,7,6,2,3]
for k,(a,b) in enumerate(zip(path,path[1:])):
    record('B',(a,F(4-k,5)),(b,F(k+1,5)))
for col,path in [('C',[0,2,3,1,4]),('D',[6,7,5,4,0])]:
    record(col,(path[0],F(1)))
    for k,(a,b) in enumerate(zip(path,path[1:])):
        record(col,(a,F(k+1,5)),(b,F(4-k,5)))
allP=[]
def cube_coords(a):
    d=lcm(*(q.denominator for q in a))
    return tuple(int(q*d) for q in a)+(d,)
def det_hom(a,b,c,d):
    v=[tuple(x*a[3]-y*p[3] for x,y in zip(p[:3],a[:3])) for p in (b,c,d)]
    return dot(cross(v[0],v[1]),v[2])
for col,restr in spec:
    T=tuple(j for j,w in restr)
    for it in range(9999):
        x=project(sample_pos(T),T)
        vals=[dot(f,(*x,1)) for f in fs]
        if {i for i,v in enumerate(vals) if v==max(vals)}!=set(T):continue
        X=cube_coords(x)
        if any(det_hom(a,b,c,X)==0 for a,b,c in combinations(allP,3)):continue
        allP.append(X);break
    else: raise ValueError(f'no rational support hypothesis for {col,T}')
assert len(allP)==40
for a,b,c,d in combinations(allP,4): assert det_hom(a,b,c,d)
mass={c:[F(0)]*8 for c in 'ABCD'}
for X,(col,rr) in zip(allP,spec):
    vals=[dot(f,X) for f in fs]
    assert set(i for i,v in enumerate(vals) if v==max(vals))==set(j for j,_ in rr)
    for j,w in rr:mass[col][j]+=w
assert [sum(mass[c]) for c in 'ABCD']==[24,6,5,5]
for i in range(8):
    assert mass['A'][i]==3 and sum(mass[c][i] for c in 'BCD')==2
    assert max(0,mass['B'][i]-1)-(max(0,mass['C'][i]-1)+max(0,mass['D'][i]-1))/2==-F(1,10)
P=[r for r,(col,S) in enumerate(spec) if col in 'CD' or r==24]
K=sum(min(2,len({spec[r][0] for r in P if i in {j for j,_ in spec[r][1]}})) for i in range(8))
assert len(P)==11 and K==10
print('40 rational points in general position; exact incidence and equal mass checks passed.')
print('Weighted value −1/10 in all 8 cells; Hall subset',len(P),'points, capacity',K)
print({c:[str(y) for y in v] for c,v in mass.items()})

# Coarsen H together with the cross-positive D cell, and verify one weak
# separating plane against every outside support. All tests are homogeneous
# integer signs; no numerical geometry package is used.
def plane(a,b,c):
    return tuple((-1)**j*dot(tuple(a[k] for k in range(4) if k!=j),
        cross(tuple(b[k] for k in range(4) if k!=j),tuple(c[k] for k in range(4) if k!=j))) for j in range(4))
support=[{p for p,(_,rr) in enumerate(spec) if any(i==b for b,_ in rr)} for i in range(8)]
merged=set().union(*support[:5])
for j in (5,6,7):
    sep=None
    for a,b,c in combinations(sorted(merged|support[j]),3):
        q=plane(allP[a],allP[b],allP[c])
        left=[dot(q,allP[z]) for z in merged]
        right=[dot(q,allP[z]) for z in support[j]]
        if (min(left)>=0 and max(right)<=0) or (max(left)<=0 and min(right)>=0):
            sep=(a,b,c)
            break
    assert sep is not None
    print('Merged cells 0..4 vs cell',j+1,'have an exact weak separator through point indices',sep)
