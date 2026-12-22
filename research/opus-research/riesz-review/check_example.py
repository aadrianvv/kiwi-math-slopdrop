"""Independent check of the 7-dimensional body of PROOF.md section 6 (floating point, tau = 1/sqrt 2).
Vertices by qhull from the 210 defining inequalities; then: every facet and the body are
centrally symmetric; the facet vectors lie in the stated group (rank 8 exhibited exactly);
no segment summand (every edge direction has a 2-face containing exactly one edge of that direction)."""
import itertools, math
import numpy as np
from scipy.spatial import HalfspaceIntersection
import sympy as sp
tau = 1/math.sqrt(2)
A=[];b=[]
def add(v,c): A.append(v); b.append(c)
def E(i,s=1.): v=np.zeros(7); v[i]=s; return v
S=(1.,-1.)
for off in (0,3):
    for i,j in itertools.combinations(range(3),2):
        for s in S:
            for t in S: add(E(off+i,s)+E(off+j,t),1)
for i in range(3):
    for s in S: add(E(3+i,s),.75)
hs=[(E(i,s),1.) for i in range(3) for s in S]
ks=[(np.zeros(7),.75)]+[(E(3+i,s),1.) for i in range(3) for s in S]+\
   [(E(3,a)+E(4,c)+E(5,e),1.5) for a in S for c in S for e in S]
for s in S:
    for u,c in hs:
        for w,e in ks: add(E(6,s)+u+tau*w,c+tau*e)
A=np.array(A);b=np.array(b)
print("inequalities",len(b))
hi=HalfspaceIntersection(np.c_[A,-b],np.zeros(7))
V=np.unique(np.round(hi.intersections,9),axis=0)
# merge rounding twins
keep=[]
for v in V:
    if not any(np.abs(v-w).max()<1e-7 for w in keep): keep.append(v)
V=np.array(keep)
I=np.abs(V@A.T-b)<1e-7
print("vertices",len(V))
def key(M): return set(map(tuple,np.round(M,6)+0.0))
def sym(M):
    c=(M.max(0)+M.min(0))/2
    return key(2*c-M)==key(M), 2*c
bad=0; vecs=[]
for f in range(len(b)):
    M=V[I[:,f]]
    assert np.linalg.matrix_rank(M-M[0],tol=1e-6)==6
    ok,c=sym(M); bad+=not ok; vecs.append(c)
print("body symmetric",sym(V)[0]," facets not symmetric:",bad)
types=sorted({tuple(np.round(np.r_[np.sort(np.abs(v[:3]))[::-1],np.sort(np.abs(v[3:6]))[::-1],abs(v[6])],6)) for v in vecs})
for t in types: print("  2*centre type",tuple(map(float,t)))
# exact rank over Q: write t-coordinate p+q*tau
def split(t):
    for p in range(-8,9):
        for q in range(-8,9):
            if abs(t-(p/4+q/4*tau))<1e-7: return p,q
rows=[list(map(lambda x:int(round(4*x)),v[:6]))+list(split(v[6])) for v in vecs]
assert all(np.abs(np.array(r[:6])/4-v[:6]).max()<1e-7 for r,v in zip(rows,vecs))
print("rank over Q of the facet vectors:",sp.Matrix(sorted(set(map(tuple,rows)))).rank())
# edges and 2-faces
from collections import defaultdict
n=len(V); bits=[sum(1<<int(f) for f in np.nonzero(I[i])[0]) for i in range(n)]
def rk(mask):
    fs=[f for f in range(len(b)) if mask>>f&1]
    return np.linalg.matrix_rank(A[fs],tol=1e-7) if fs else 0
edges=[]
for i in range(n):
    for j in range(i):
        m=bits[i]&bits[j]
        if bin(m).count("1")>=6 and rk(m)==6: edges.append((i,j,m))
print("edges",len(edges))
def d(e):
    w=V[e[0]]-V[e[1]]; w=w/np.linalg.norm(w)
    k=np.nonzero(np.abs(w)>1e-7)[0][0]
    return tuple(np.round(w*np.sign(w[k]),6)+0.0)
inc=defaultdict(list)
for k,e in enumerate(edges): inc[e[0]].append(k); inc[e[1]].append(k)
faces={}
for v,L in inc.items():
    for x,y in itertools.combinations(L,2):
        m=edges[x][2]&edges[y][2]
        if m not in faces and rk(m)==5: faces[m]=None
print("2-faces",len(faces))
D=defaultdict(bool)
for e in edges: D[d(e)]|=False
for m in faces:
    c=defaultdict(int)
    for e in edges:
        if e[2]&m==m: c[d(e)]+=1
    for w,k in c.items():
        if k==1: D[w]=True
print("edge directions",len(D)," directions that could carry a segment summand:",[w for w,x in D.items() if not x])
