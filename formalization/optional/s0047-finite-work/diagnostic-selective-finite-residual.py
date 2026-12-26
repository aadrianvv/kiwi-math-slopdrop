"""Numerical (not kernel) finite split-square residual audit.

Verified runs: degrees 37, 39, 41 and 43 (uses their checked route catalogues).
Usage from repository root:
  python formalization/optional/s0047-finite-work/diagnostic-selective-finite-residual.py 39 formalization
Optional fourth argument: full per-target result JSON path.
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
rows=[]
for r in parts(n,n):
    w=class_size(r);x=char(source,r);x2=char(source,square(r))
    assert N%w==0
    rows.append((r,w,x,x2,math.isqrt(N//w),n-r.count(1)))
print('classes',len(rows),'source support',sum(x!=0 for r,w,x,x2,z,m in rows),flush=True)
assert sum(w*x*x for r,w,x,x2,z,m in rows)==N
assert all(x==0 for r,w,x,x2,z,m in rows if (n-len(r))%2)
U=sum(w*x2*x2 for r,w,x,x2,z,m in rows)
support=sorted((m,r,w*x*x,z) for r,w,x,x2,z,m in rows if x)
support2=[(r,w*x*x,w*x2,(-1)**(n-len(r))) for r,w,x,x2,z,m in rows if x or x2]
ks=[3,5,6,8,10,12,15,20,25,30,37]
tail={k:sum(weight*z for m,r,weight,z in support if m>k) for k in ks}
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

def fast(v):
    v=min(v,transpose(v),key=lambda l:(len(l),l))
    i=0;K=0
    for k in ks:
        while i<len(support) and support[i][0]<=k:
            m,p,w,z=support[i];K+=w*char(v,p);i+=1
        L=K-tail[k]
        if L>0 and L*L>N*U:return (k,i,L)
    return (None,i,K)

counts=Counter();passed=[];failed=[]
for j,v in enumerate(res):
    k,i,L=fast(v)
    counts[str(k)]+=1
    if k is None:failed.append(v)
    else:passed.append((v,k,i,L))
    if j%20==0:char.cache_clear();strips.cache_clear();dim.cache_clear()
    if j%500==0:print('envelope',j+1,'of',len(res),len(passed),'pass',len(failed),'fallback',flush=True)

def exact(v):
    vv=min(v,transpose(v),key=lambda l:(len(l),l));dual=vv!=v
    O=T=0
    for p,wo,wt,sg in support2:
        y=char(vv,p)
        O+=wo*y # odd source characters vanish
        T+=wt*y*(sg if dual else 1)
    assert (O+T)%(2*N)==0 and (O-T)%(2*N)==0
    return ((O+T)//(2*N),(O-T)//(2*N))
exact_rows=[]
for j,v in enumerate(failed):
    a,b=exact(v)
    assert min(a,b)>0,(v,a,b)
    exact_rows.append((v,a,b))
    if j%5==0:char.cache_clear();strips.cache_clear();dim.cache_clear()
    if j%25==0:print('fallback',j+1,'of',len(failed),flush=True)
assert len(passed)+len(exact_rows)==len(res)
digest=lambda x:hashlib.sha256(json.dumps(x,separators=(',',':'),sort_keys=True).encode()).hexdigest()
summary={'degree':n,'source':source,'classes':len(rows),'source_support':len(support),'residual_superset':len(res),'universal_envelope_passes':len(passed),'exact_remaining_passes':len(exact_rows),'cutoff_counts':dict(counts),'minimum_exact_split_multiplicity':min(min(a,b) for _,a,b in exact_rows),'source_row_digest':digest(rows),'envelope_result_digest':digest(passed),'exact_result_digest':digest(exact_rows),'scope':'Numerical residual superset only; not a new Lean degree certificate.'}
print(json.dumps(summary,indent=2))
if len(sys.argv)>3:
    Path(sys.argv[3]).write_text(json.dumps({'summary':summary,'envelope':passed,'exact':exact_rows},separators=(',',':'))+'\n')
