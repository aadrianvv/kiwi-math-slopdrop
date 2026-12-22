"""Referee test of Proposition 2.1, written without looking at the author's script.
For a FIXED walk u the statement "every word W with P(u) induced in G(W) contains u+s in W or in W^-"
only depends on the restriction of W to the image of P(u).  So its negation is one finite SAT instance:
unknown = host row of each vertex + a total host order.  UNSAT = proposition holds for this u and ALL hosts.
R = repeats per block (paper: 7).  P with fewer repeats is an induced subgraph of P with 7, so UNSAT for
R<7 implies UNSAT for 7.  COPIES = copies of u in v (paper: 3)."""
import sys, time, itertools
from pysat.solvers import Solver
def pattern(u,R,copies):
    l=max(u)+1; p=list(range(1,l+2))
    for e in u*copies: p+= [e,e+1]*R
    return p
def adj(w,i,j):           # i<j in time
    return w[i]==w[j]+1
def build(u,R=7,copies=3,forbid=('fwd','rev')):
    p=pattern(u,R,copies); n=len(p)
    A=[[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n): A[i][j]=A[j][i]=adj(p,i,j)
    dist={0:0}; q=[0]
    for x in q:
        for y in range(n):
            if A[x][y] and y not in dist: dist[y]=dist[x]+1; q.append(y)
    assert len(dist)==n,'pattern must be connected'
    cnt=itertools.count(1); S=Solver('cadical153')
    row=[{r:next(cnt) for r in range(-dist[x],dist[x]+1) if (r-dist[x])%2==0} for x in range(n)]
    # parity of the host row is forced by connectivity, rows normalised by row(vertex 0)=0
    for x in range(n):
        v=list(row[x].values()); S.add_clause(v)
        for a,b in itertools.combinations(v,2): S.add_clause([-a,-b])
    o={}
    for i in range(n):
        for j in range(i+1,n): o[i,j]=next(cnt); o[j,i]=-o[i,j]
    for i in range(n):
        for j in range(i+1,n):
            for k in range(j+1,n):
                S.add_clause([-o[i,j],-o[j,k],o[i,k]]); S.add_clause([o[i,j],o[j,k],-o[i,k]])
    for x in range(n):
        for y in range(n):
            if x==y: continue
            for r,vr in row[x].items():
                if A[x][y]:
                    if x<y: S.add_clause([-vr]+[row[y][t] for t in (r-1,r+1) if t in row[y]])
                    if r-1 in row[y]: S.add_clause([-vr,-row[y][r-1],o[x,y]])     # higher is earlier
                elif r-1 in row[y]: S.add_clause([-vr,-row[y][r-1],o[y,x]])        # lower is earlier
    M=max(dist.values())+max(u)+1; h=len(u)
    for mode in forbid:
        sg=1 if mode=='fwd' else -1
        # W^- contains u+s  <=>  W read backwards contains -u-s
        for s in range(-M,M+1):
            prev=None
            for i,ui in enumerate(u):
                r=sg*(ui+s); occ=[x for x in range(n) if r in row[x]]
                if i==h-1:
                    cur=None
                else: cur={x:next(cnt) for x in occ}
                for x in occ:
                    head=[cur[x]] if cur else []
                    if prev is None: S.add_clause([-row[x][r]]+head)
                    else:
                        for z,vz in prev.items():
                            if z!=x: S.add_clause([-vz,-row[x][r],-(o[z,x] if sg==1 else o[x,z])]+head)
                prev=cur
    return S,p,row,o
def run(u,**k):
    t=time.time(); S,p,row,o=build(u,**k); r=S.solve(); w=None
    if r:
        m=set(v for v in S.get_model() if v>0); n=len(p)
        rows=[next(a for a,v in row[x].items() if v in m) for x in range(n)]
        order=sorted(range(n),key=lambda x:sum(1 for z in range(n) if z!=x and ((o[z,x] in m) if o[z,x]>0 else (-o[z,x] not in m))))
        w=[rows[x] for x in order]
        # independent check of the model
        pos={x:i for i,x in enumerate(order)}
        for i in range(n):
            for j in range(i+1,n):
                a,b=sorted((pos[i],pos[j])); assert (w[a]==w[b]+1)==(p[i]==p[j]+1)
    S.delete(); print('u=',u,k,'n=',len(p),'negation','SAT' if r else 'UNSAT','%.1fs'%(time.time()-t),flush=True); return r,w
def walks(h):
    for st in itertools.product((1,-1),repeat=h-1):
        w=[0]
        for d in st: w.append(w[-1]+d)
        if min(w)>=0 and w[-1]==1: yield w
def contains(w,u):
    for s in range(min(w)-min(u),max(w)-max(u)+1):
        i=0
        for x in w:
            if i<len(u) and x==u[i]+s: i+=1
        if i==len(u): return True
    return False
rev=lambda w:[-x for x in reversed(w)]
if __name__=='__main__':
    ok=True
    print('--- full gadget (7 repeats, 3 copies), all hosts'); ok&=not run([0,1])[0]; ok&=not run([0,1,2,1])[0]
    print('--- positive controls: these negations must be SAT, and each witness host is re-checked')
    # shortest walk for which one orientation alone is not automatic (found by search, h=14)
    u=next(u for h in range(8,16,2) for u in walks(h) if not contains(rev(pattern(u,1,3)),u))
    for f in (('fwd',),('rev',)):
        r,w=run(u,R=1,forbid=f); ok&=r
        if r: ok&= (contains(w,u),contains(rev(w),u))==((False,True) if f==('fwd',) else (True,False))
    for u in ([0,1,2,3,2,1],[0,1,2,3,4,3,2,1]):
        r,w=run(u,R=3,copies=1); ok&=r
        if r: print('   one copy of u is not enough; witness host',w); ok&= not contains(w,u) and not contains(rev(w),u)
    for h in (4,6,8):
        print('--- all walks with h=%d, 3 repeats (implies 7 repeats), all hosts'%h)
        for u in walks(h): ok&=not run(u,R=3)[0]
    print('ALL EXPECTED' if ok else 'UNEXPECTED RESULT')
