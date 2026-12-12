#!/usr/bin/env python3
"""Sanity check for the composite graded-filler group (entry P3f):
mixed-sign-composite-graded-fillers.md, universal-carry-certificate.md,
composite-scheduling.md, mixed-sign-prime-carries.md.  Standard library only.

SANITY-ONLY: the proofs use no computation.  The grouped-count checks quoted in
mixed-sign-composite-graded-fillers.md (116, 46 and 790 parameter choices) were not bundled;
this script is an independent, smaller replacement.

Family 1 (P=p^e, a=P-1, B=P-p-1, 1<t<p, gcd(t,a)=1; parts B_i = t+1 near-equal distinct
integers) and the no-progression family (CRT choice of j, a=P-j, B=P-j(L+1)):
primitivity, no zero-sum subset, C_0 = Pt, the carry gcds d_{p,h} (P at h=1, p^{e-h+1} for
h>=2, all < a for h>=2), the q-certificate gcds, the low source and its slot budget
(spare raw stock t, resp. jt), the admissible multipliers {1,P} (resp. {j,P}), and the
p-valuation t of the cycle profile increment.  The example (778,779,780,782), C_0 = 9375.
Universal congruence (forward direction) and the one-positive reduction r(gd) = H(d) mod p
on random finite sets for four small lists; the one-positive hypothesis for (-1,-1,-2,2).
"""
import math, itertools, random
from collections import Counter
from functools import reduce
def vp(x,p):
    e=0
    while x%p==0: x//=p; e+=1
    return e
def primes(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0: out.append(d)
        while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return out
def C0(m):  # m: Counter coefficient->multiplicity
    ps=set()
    for k,v in m.items(): ps|=set(primes(v))
    c=1
    for p in ps:
        c*=p**min(vp(v,p) for k,v in m.items() if k%p)
    return c
def carry(m,p,h):
    m=Counter(m); q=p**h
    while True:
        bad=[k for k in m if m[k]>=q]
        if not bad: return +m
        k=min(bad,key=abs)
        s=m[k]//q; m[k]-=s*q; m[p*k]+=s*(q//p)
def parts(B,t,P):
    n=t+1; c=(B-n*(n-1)//2)//n
    ps=[c+i for i in range(n)]; ps[-1]+=B-sum(ps)
    assert len(set(ps))==n and all(x>0 and t*x<P for x in ps), (B,t,P,ps)
    return ps
def family(p,e,t,j=None,L=None,crt=True):
    P=p**e
    if L is None:
        a=P-1;B=P-p-1;anch=(p-1)*t; jj=1; LL=p
    else:
        a=P-j;B=P-j*(L+1); anch=(L-1)*t; jj=j; LL=L
    Bs=parts(B,t,P)
    m=Counter({P*t*b:1 for b in Bs}); m[-a]+=P*t; m[-a*P]+=anch
    return P,a,B,Bs,m,jj,LL
fails=0; n=0
def chk(cond,msg):
    global fails
    if not cond: fails+=1; print('FAIL',msg)
# Family 1
for p in (3,5,7,11):
    for t in range(2,p):
        for e in range(2,10 if p==3 else (8 if p<11 else 5)):
            P=p**e; a=P-1
            if math.gcd(t,a)!=1: continue
            try: P,a,B,Bs,m,_,_=family(p,e,t)
            except AssertionError: continue
            n+=1
            coeffs=list(m.elements())
            chk(reduce(math.gcd,map(abs,m))==1,('prim',p,e,t))
            chk(C0(m)==P*t,('C0',p,e,t,C0(m)))
            # no zero-sum: positive subset sums Pt*sum(B_I) never multiple of a
            for r in range(1,len(Bs)+1):
                for I in itertools.combinations(Bs,r): chk((P*t*sum(I))%a!=0,('zs',p,e,t))
            for h in range(1,e+1):
                T=carry(m,p,h); d=reduce(math.gcd,map(abs,T))
                exp=P if h==1 else p**(e-h+1)
                chk(d==exp,('dph',p,e,t,h,d,exp))
                if h>=2: chk(d<a,('cert<a',p,e,t,h))
            T=carry(m,p,1)
            chk(sorted(T.items())==sorted(Counter({**{P*t*b:1 for b in Bs},-a*P*p:t}).items()),('lowsource',p,e,t,dict(T)))
            for q in primes(t):
                for h in range(1,vp(t,q)+1):
                    d=reduce(math.gcd,map(abs,carry(m,q,h))); chk(d<=q**vp(t,q) and d<a,('qcert',p,e,t,q,h,d))
            chk(P*t-t*B-p*t==t,('spare',))
            chk([x for x in range(1,P+1) if (x-P)%a==0]==[1,P],('mult',))
            # cycle increment valuation
            # cycle profile increment (pt)!/t! * (Pt)!/(P!)^t has p-valuation t
            val=vp(math.factorial(p*t)//math.factorial(t),p)+vp(math.factorial(P*t)//math.factorial(P)**t,p) if P*t<=20000 else vp(math.factorial(p*t)//math.factorial(t),p)
            chk(val==t,('cyc',))
print('family 1:',n,'parameter choices')
# example in text
P,a,B,Bs,m,_,_=family(5,5,3); print('example parts',Bs,'C0',C0(m)); chk(Bs==[778,779,780,782] and C0(m)==9375,'example')
# CRT family (every large exponent)
n2=0
for p in (2,3,5):
    for t in range(1,10):
        if t%p==0: continue
        M=reduce(lambda x,y:x*y,primes(t),1)
        s=1
        while p**s<=t: s+=1
        L=p**s
        for e in range(s+4,s+9):
            P=p**e
            j=next(j for j in range(1,p*M+1) if j%p==1%p and (j-(P-1))%M==0)
            a=P-j; B=P-j*(L+1)
            if not (0<B<a and P<2*a): continue
            try: P,a,B,Bs,m,jj,LL=family(p,e,t,j=j,L=L,crt=True)
            except AssertionError: continue
            n2+=1
            chk(math.gcd(a,P*t)==1 and math.gcd(a,B)==1,('crt gcd',p,t,e))
            chk(reduce(math.gcd,map(abs,m))==1,('prim2',p,t,e))
            chk(C0(m)==P*t,('C0b',p,t,e,C0(m)))
            T=carry(m,p,1); chk(reduce(math.gcd,map(abs,T))==P,('lowgcd2',p,t,e))
            chk(P*t-t*B-j*L*t==j*t and j*L>j*t,('spare2',))
            chk(sorted(x for x in range(1,P+1) if (x-P)%a==0)==sorted({j,P}),('mult2',))
            for h in range(2,e+1):
                d=reduce(math.gcd,map(abs,carry(m,p,h))); chk(d==p**(e-h+1) and d<a,('dph2',p,t,e,h,d))
print('CRT family:',n2,'parameter choices')

# Universal divisibility (forward direction) and the one-positive reduction on random finite sets
random.seed(1)
def counts(ks,A):
    c=Counter()
    for tup in itertools.product(A,repeat=len(ks)):
        c[sum(k*x for k,x in zip(ks,tup))]+=1
    return c
n3=0
for ks,p,hs in (((6,-1,-1,-1,-3,-3),3,(1,)),((8,-1,-1,-2,-3,-3),2,(1,2)),((2,-1,-1,-2),2,(1,)),((4,-1,-1,-1,-1,-2),2,(1,2,3))):
    m=Counter(ks)
    for h in hs:
        d=reduce(math.gcd,map(abs,carry(m,p,h)))
        for trial in range(25):
            A=random.sample(range(1,40),6)
            for nn,v in counts(ks,A).items():
                if nn>0 and nn%d: n3+=1; chk(v%(p**h)==0,('univ',ks,h,nn,v))
    # one-positive reduction r(gd) = H(d) mod p
    T=carry(m,p,1); g=reduce(math.gcd,map(abs,T)); red=[k//g for k in T.elements()]
    for trial in range(10):
        A=random.sample(range(1,30),6); R=counts(ks,A); H=counts(red,A)
        for nn,v in R.items():
            if nn>0 and nn%g==0: chk((v-H[nn//g])%p==0,('onepos',ks,nn))
print('universal congruence checks:',n3)
# hypothesis of the one-positive theorem for (-1,-1,-2,2), used by P3c
T=carry(Counter((2,-1,-1,-2)),2,1); g=reduce(math.gcd,map(abs,T)); Bq=2//g; K=[-k//g for k in T.elements() if k<0]
print('(-1,-1,-2,2): terminal',sorted(T.elements()),'g',g,'B',Bq,'K',K,'(g-1)(S-B)=',(g-1)*(sum(K)-Bq),'< min K =',min(K)); chk((g-1)*(sum(K)-Bq)<min(K) and C0(Counter((2,-1,-1,-2)))==2,'P3c hyp')
print('ALL PASS' if fails==0 else 'FAILURES %d'%fails)
