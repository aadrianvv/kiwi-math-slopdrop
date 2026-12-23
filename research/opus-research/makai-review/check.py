# Independent check. Parses PROOF.md only; exact Fractions; shares no code with verify.py.
import re,sys
from fractions import Fraction as F
from itertools import combinations
txt=open(sys.argv[1],encoding='utf8').read().replace('−','-')
def tuples(s): return [tuple(int(x) for x in t.split(',')) for t in re.findall(r'\(([-\d, ]+)\)',s)]
P={};V={};fn={};printed={}
for line in txt.splitlines():
    c=[x.strip() for x in line.strip().strip('|').split('|')]
    if len(c)==4 and re.fullmatch(r'[0-6]',c[0]):
        i=int(c[0]);P[i]=tuples(c[1])[0];V[i]=tuples(c[2]);assert len(V[i])==int(c[3])
    if len(c)==3 and re.fullmatch(r'[0-6]{2}',c[0]):
        k=(int(c[0][0]),int(c[0][1]));fn[k]=tuples(c[1])[0];printed[k]=[int(x) for x in c[2].split(',')]
assert sorted(P)==list(range(7)) and sorted(fn)==list(combinations(range(7),2))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
eps=None;mingap=1
for (i,j),f in sorted(fn.items()):
    assert all(dot(f,v)==0 for v in V[i]+V[j]),(i,j)
    val=[dot(f,P[l]) for l in range(7)]
    assert val==printed[i,j],('printed',i,j,val)
    lo,hi=val[i],val[j]
    for l in range(7):
        if l in(i,j):continue
        assert lo<val[l]<hi,(i,j,l)
        mingap=min(mingap,F(val[l]-lo,hi-lo),F(hi-val[l],hi-lo))
        for v in V[l]:
            d=dot(f,v)
            if d:
                b=F(hi-val[l],d) if d>0 else F(val[l]-lo,-d)
                eps=b if eps is None else min(eps,b)
print('table OK; min relative gap',float(mingap),' sup eps (p+eps*v, one v at a time; hull => enough) =',float(eps))
e=eps/2   # own choice; convexity: extremes over conv{p,p+ev} are at these vertices
def rank(M):
    M=[list(map(F,r)) for r in M];r=0
    for c in range(len(M[0])):
        q=next((x for x in range(r,len(M)) if M[x][c]),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]
        for x in range(r+1,len(M)):
            m=M[x][c]/M[r][c]
            M[x]=[a-m*b for a,b in zip(M[x],M[r])]
        r+=1
        if r==len(M):break
    return r
def pt(i,*ts): # p_i + e*sum t v
    q=[F(x) for x in P[i]]
    for t,v in zip(ts,V[i]): q=[a+e*t*b for a,b in zip(q,v)]
    return tuple(q)
T=[]
for i in (0,1):
    for a in (0,1):
        for b in (0,1): T.append((i,a,b,[pt(i)+(a,b),pt(i,1)+(a,b),pt(i,0,1)+(a,b)]))
for i in (2,3,4,5):
    # triangle inside rectangle [p,p+ev]x{a}x[0,1]
    for a in (0,1): T.append((i,a,None,[pt(i)+(a,0),pt(i,1)+(a,0),pt(i)+(a,1)]))
T.append((6,None,None,[pt(6)+(0,0),pt(6)+(1,0),pt(6)+(0,1)]))
T=[(i,a,b,[tuple(map(F,x)) for x in t]) for i,a,b,t in T]
assert len(T)==17 and len({frozenset(t[3]) for t in T})==17
for t in T:
    v=t[3];assert rank([[x-y for x,y in zip(v[k],v[0])] for k in(1,2)])==2
allv=[x for t in T for x in t[3]];assert len(allv)==51
print('distinct vertices',len(set(allv)),'hull dim',rank([[x-y for x,y in zip(v,allv[0])] for v in allv[1:]]))
n=0
for s,t in combinations(T,2):
    if s[0]!=t[0]: f=tuple(fn[s[0],t[0]])+(0,0)
    elif s[1]!=t[1]: f=(0,0,0,0,1,0)
    else: f=(0,0,0,0,0,1)
    A={dot(f,x) for x in s[3]};B={dot(f,x) for x in t[3]}
    assert len(A)==len(B)==1 and A!=B
    lo,hi=sorted(A|B);assert all(lo<=dot(f,x)<=hi for x in allv);n+=1
print('pairs OK',n)
if __name__=='__main__' and len(sys.argv)>2:
    # independent of the given functionals: exact LP (z3 rationals) for EVERY pair, plus strictness diagnostics
    from z3 import Real,Solver,RealVal,sat
    q=lambda x:RealVal(str(x))
    cnt=0
    for s,t in combinations(T,2):
        S=Solver();g=[Real('g%d'%k) for k in range(6)]
        L=lambda x:sum(g[k]*q(x[k]) for k in range(6))
        c=[Real('c')][0]
        for x in s[3]:S.add(L(x)==c)
        for x in t[3]:S.add(L(x)==c+1)
        for x in allv:
            y=L(x);S.add(y>=c,y<=c+1)
        assert S.check()==sat,(s[:3],t[:3])
        m=S.model();w=[m.eval(h,model_completion=True).as_fraction() for h in g]
        z=[dot(w,x) for x in allv];A={dot(w,x) for x in s[3]};B={dot(w,x) for x in t[3]}
        assert len(A)==len(B)==1 and min(z)==A.pop() and max(z)==B.pop() and min(z)<max(z);cnt+=1
    print('LP without given functionals: feasible for',cnt,'pairs')
    # strict: is there f with s = P∩H', t = P∩H'' ?
    bad=0
    for s,t in combinations(T,2):
        S=Solver();g=[Real('g%d'%k) for k in range(6)];c=Real('c')
        L=lambda x:sum(g[k]*q(x[k]) for k in range(6))
        for x in s[3]:S.add(L(x)==c)
        for x in t[3]:S.add(L(x)==c+1)
        for x in allv:
            if x in s[3] or x in t[3]:continue
            y=L(x);S.add(y>c,y<c+1)
        if S.check()!=sat:bad+=1
    print('pairs NOT strictly antipodal in this realisation:',bad)
