"""Numerical selective sufficient condition using weighted square-root fibres and two Parseval residuals.

No nonselected source character is evaluated. Unresolved targets are not counterexamples.

Usage from repository root:
  python formalization/optional/s0047-finite-work/sparse-source-envelope.py 37 formalization result.json 1000
Arguments: degree, formalization source directory, optional JSON output,
optional largest source prefix (default 500).
"""
from collections import Counter
from functools import cache
from pathlib import Path
import math, json, re, sys, hashlib

n=int(sys.argv[1]);assert n in (37,39,41,43), "tested degrees: 37,39,41,43";root=Path(sys.argv[2]) if len(sys.argv)>2 else Path('formalization')
S=root/'KiwiLean/S0047'
N=math.factorial(n)

@cache
def parts(n,k):
    if n==0:return ((),)
    if k==0:return ()
    return parts(n,k-1)+tuple((k,)+r for r in parts(n-k,k)) if k<=n else parts(n,n)

@cache
def transpose(l):
    return tuple(sum(v>i for v in l) for i in range(l[0] if l else 0))

@cache
def dim(l):
    z=transpose(l)
    return math.factorial(sum(l))//math.prod(l[i]-j+z[j]-i-1 for i in range(len(l)) for j in range(l[i]))

@cache
def strips(l,k):
    b=tuple(v+len(l)-i-1 for i,v in enumerate(l));out=[]
    for i,x in enumerate(b):
        y=x-k
        if y<0 or y in b:continue
        bb=sorted(b[:i]+b[i+1:]+(y,),reverse=True)
        nu=tuple(z for j,t in enumerate(bb) if (z:=t-len(l)+j+1)>0)
        out.append((nu,(-1)**sum(y<z<x for z in b)))
    return out

@cache
def char(l,r):
    if not r:return int(not l)
    if r[0]==1:return dim(l)
    return sum(sign*char(a,r[1:]) for a,sign in strips(l,r[0]))

def square(r):
    return tuple(sorted(sum(((k,) if k%2 else (k//2,k//2) for k in r),()),reverse=True))

def class_size(r):
    return N//math.prod(i**k*math.factorial(k) for i,k in Counter(r).items())

read=lambda p:S.joinpath(p).read_text()
srcs=read('FiniteSources.lean').split('def sourceTable')[1].split('def finiteSourceRows')[0]
sources=[tuple(map(int,re.findall(r'\d+',x))) for x in re.findall(r'\[([0-9,]+)\]',srcs)]
source=sources[n-10]
assert sum(source)==n and transpose(source)==source
# Source-free class catalogue; no source character read here.
cat=[]; sf=Counter()
for p in parts(n,n):
    w=class_size(p);z=N//w;cat.append((p,w,z));sf[square(p)]+=w
cm={p:(w,z) for p,w,z in cat}
roots=sorted(((sf[p]//w,p,w) for p,w,z in cat),reverse=True)
assert all(sf[p]%w==0 for p,w,z in cat)
K=12; knownU=0;normU=0
for r,p,w in roots[:K]:
    x=char(source,p);e=w*x*x;knownU+=r*e;normU+=e
Ubound=knownU+roots[K][0]*(N-normU)
ordrows=sorted([(z,p,w) for p,w,z in cat if (n-len(p))%2==0],reverse=True)
max_reads=int(sys.argv[4]) if len(sys.argv)>4 else 500
cutoffs=[z for z in [1,3,5,10,20,50,100,200,500,1000] if z<=max_reads]
selected=[];E=0;Es={}
for i,(z,p,w) in enumerate(ordrows[:max(cutoffs)],1):
    x=char(source,p);v=w*x*x;selected.append((p,w,v));E+=v
    if i in cutoffs:Es[i]=E
print('class catalogue',len(cat),'Ubound/root-known',K,'source norm read max',len(selected),flush=True)
char.cache_clear();strips.cache_clear();dim.cache_clear()
# A superset of RadiusResidual 15 targets at degree 37. We use only
# the strip and the explicitly checked rectangular/route catalogues;
# the additional negated HasTransfer condition is deliberately ignored.
data=read(f'FiniteRoutes{n}.lean').split(f'def routeTable{n}')[1].split('theorem routeTable')[0]
patterns=[tuple(map(int,re.findall(r'\d+',x))) for x in re.findall(r'\[([0-9,]+)\]',data)]
rectdata=read('FiniteDonorRectangles.lean').split('def rectangles')[1].split('theorem rectangles_valid')[0]
rect=[]
for x in re.findall(r'⟨([^⟩]+)⟩',rectdata):
    m=re.match(r'(\d+),(\d+),(\d+),\[[0-9,]+\],\[[0-9,]+\],\[[0-9,]+\],(\d+),(\d+),',x)
    if m:
        t,don,h,a,b=map(int,m.groups())
        if t==n-10:rect.append((h,a+b))
stripdata=read('FiniteStripReconstructionTable.lean').split('def stripData')[1].split('def stripDonor')[0]
st=[list(map(lambda x:tuple(map(int,x.split(','))),m)) for m in re.findall(r'\(\d+,\[([0-9,]+)\],\[([0-9,]+)\],\[[0-9,]+\]\)',stripdata)]
gap=sum(map(sum,st[n-16]))
print('routes',len(patterns),'rect',rect,'gap',gap,flush=True)
tri=read('FiniteTrianglePeelTable.lean').split('def triLayout')[1].split('def triIndex')[0];tg=[sum(map(int,a.split(',')))+sum(map(int,b.split(','))) for i,k,a,b in re.findall(r'\((\d+),(\d+),\[([0-9,]+)\],\[([0-9,]+)\],',tri) if int(i)==n-10]
if tg:gap=min(gap,*tg)
r=lambda v,i:v[i] if i<len(v) else 0
c=lambda w,i:sum(x>i for x in w)
def fits(w,v):
    return all(r(v,i+1)+c(w,i)<=r(v,i)+c(w,i+1) for i in range(sum(w))) and c(w,0)+2<=r(v,0) and (c(w,2)<r(v,2) or c(w,1)+3<=r(v,1))
def rectfits(h,b,v):
    return r(v,h)+b<=r(v,h-1) and b+2<=r(v,0) and (b<r(v,2) or b+3<=r(v,1) or (h<=2 and r(v,2)>0))
res=[v for v in parts(n,n) if 7<=len(v)<=n-4 and v[0]>1 and v[0]<max(2,v[1])+gap and not any(fits(w,v) for w in patterns) and not any(rectfits(h,b,v) for h,b in rect)]
print('residual',len(res),flush=True)

def test(v):
    v=min(v,transpose(v),key=lambda l:(len(l),l));O=0;Y=0
    for i,(p,w,e) in enumerate(selected,1):
        y=char(v,p);O+=e*y;Y+=w*y*y
        if i not in Es:continue
        # All omitted even source types have z <= the next class centralizer.
        z=ordrows[i][0];r=N-Es[i];ty=N-Y
        assert r>=0 and ty>=0
        cap=math.isqrt(min(N,ty)*z//N)
        L=O-r*cap
        if L>0 and L*L>N*Ubound:return i
    return None
counts=Counter(); fails=[]
for j,v in enumerate(res):
    i=test(v);counts[str(i)]+=1
    if i is None:fails.append(v)
    if j%20==0:char.cache_clear();strips.cache_clear();dim.cache_clear()
    if j%500==0:print('checked',j+1,'of',len(res),'unresolved',len(fails),flush=True)
summary={'n':n,'root_class_reads':K,'ordinary_class_read_cap':max(cutoffs),'source_row_bound':Ubound,'residual_superset':len(res),'pass':len(res)-len(fails),'unresolved':len(fails),'cutoffs':dict(counts),'scope':'Numerical selective sufficient condition only. Unresolved are not counterexamples.'};print(json.dumps(summary,indent=2));
if len(sys.argv)>3:Path(sys.argv[3]).write_text(json.dumps({'summary':summary,'unresolved':fails})+'\n')
