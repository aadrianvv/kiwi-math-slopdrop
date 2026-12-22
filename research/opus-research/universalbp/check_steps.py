"""Sanity checks for PROOF.md (exact, integers/z3).  Not part of the proof.
Usage: python check_steps.py      Expected: every line ends with OK."""
import itertools, random
from fractions import Fraction
from z3 import Int, Solver, And, Or, Implies, Not, unsat, Distinct

def adj(p,i,j):            # i<j positions
    return p[i]==p[j]+1

def embed(S,p,tag=""):
    n=len(p); R=[Int(f"r{tag}{i}") for i in range(n)]; T=[Int(f"t{tag}{i}") for i in range(n)]
    S.add(Distinct(*T))
    for i in range(n):
        for j in range(i+1,n):
            e=Or(And(R[i]==R[j]+1,T[i]<T[j]),And(R[j]==R[i]+1,T[j]<T[i]))
            S.add(e if adj(p,i,j) else Not(e))
    return R,T

# --- Lemma 2.3: up and down steps.  y ; a b a+ ; a' b' a'+   rows 2 ; 0 1 0 ; 1 2 1
def step(p,ia,ib,ia2,ja,jb,ja2,name):
    S=Solver(); R,T=embed(S,p)
    S.add(R[ia]==R[ia2],R[ja]==R[ja2],R[ib]==R[ia]+1)         # type +
    good=Or(*[And(R[ja]==R[ia]+(p[ja]-p[ia])+o,R[jb]==R[ja]+1,
                  Implies(o==0,T[ia]<T[ja])) for o in (0,2)])
    S.push(); S.add(Not(good)); r=S.check(); S.pop()
    # both offsets really occur
    occ=[]
    for o in (0,2):
        S.push(); S.add(R[ja]==R[ia]+(p[ja]-p[ia])+o); occ.append(str(S.check())); S.pop()
    print(name,"negation:",r,"offsets 0/2:",occ,"OK" if r==unsat else "FAIL")
step([2,0,1,0,1,2,1],1,2,3,4,5,6,"up step")
step([1,2,1,0,1,0],0,1,2,3,4,5,"down step")

# --- Lemma 2.2: pigeonhole triple in one block (a b)^7
p=[0,1]*7; S=Solver(); R,T=embed(S,p); a=lambda c:2*(c-1); b=lambda c:2*c-1
for c in range(2,7):
    for d in range(c+1,7):
        S.add(Not(And(R[a(c)]==R[a(d)],R[b(c)]==R[b(d)],Or(R[b(c)]==R[a(c)]+1,R[b(c)]==R[a(c)]-1))))
r=S.check(); print("block triple negation:",r,"OK" if r==unsat else "FAIL")

# --- Section 2 end to end on random other representations of G(p)
def edges(w,lab):
    return {frozenset((lab[i],lab[j])) for i in range(len(w)) for j in range(i+1,len(w)) if w[i]==w[j]+1}
def contains_shift(w,u):
    for s in range(min(w)-max(u),max(w)-min(u)+1):
        k=0
        for x in w:
            if k<len(u) and x==u[k]+s: k+=1
        if k==len(u): return True
    return False
random.seed(1); bad=0; tot=0; slips=0
for u in ([0,1],[0,1,2,1],[0,1,2,3,2,1],[0,1,0,1,2,1,2,3,2,1]):
    L=max(u)+1
    p=list(range(1,L+2)); 
    for e in u*3: p+= [e,e+1]*7
    base=edges(p,list(range(len(p))))
    for trial in range(40):
        w=[(x,i) for i,x in enumerate(p)]
        for _ in range(random.randrange(0,2*len(p))):   # rotate last -> front (+2) (or inverse) graph unchanged
            if random.random()<.5: z=w[-1]; w2=[(z[0]+2,z[1])]+w[:-1]
            else: z=w[0]; w2=w[1:]+[(z[0]-2,z[1])]
            w=w2                      # always valid; re-checked by the assert below
        if random.random()<.5: w=[(-x,i) for x,i in reversed(w)]
        ww=[x for x,_ in w]; assert edges(ww,[i for _,i in w])==base
        tot+=1; ok=contains_shift(ww,u) or contains_shift([-x for x in reversed(ww)],u)
        bad+=not ok; slips+= ww!=p
print("alternative representations:",tot,"nontrivial:",slips,"failures:",bad,"OK" if bad==0 else "FAIL")

# --- Lemma 3.2, Claim 2 (expected cost of one visit), exact rational expectation on random services
bad=0
for _ in range(4000):
    K=random.randint(1,5);A=random.randint(1,6);X=Fraction(random.randint(1,12),random.randint(1,4)); B=K*A*X
    mode=random.randrange(3); N=random.randint(0,int(2*B)+3)
    if mode==0: s=[random.randrange(K) for _ in range(N)]
    elif mode==1: q=random.randint(1,8); s=[(i//q)%K for i in range(N)]
    else: s=sorted(random.randrange(K) for _ in range(N))
    E=Fraction(0)
    for j in range(K):
        for a_ in range(1,A+1):
            c=0;th=None
            for i,x in enumerate(s):
                c+= x==j
                if c>=a_*X: th=i+1;break
            E+= min(B,th) if th else B
    bad+= E/(K*A) < B/2
print("one-visit expectation failures:",bad,"OK" if bad==0 else "FAIL")

# --- Lemma 3.2, Claim 1: clock lower-bounds every greedy walk of the shift class (random small hosts)
def greedy(W,u,s,t):
    for x in u:
        while t<len(W) and W[t]!=x+s: t+=1
        if t>=len(W): return None
        t+=1
    return t                        # letters W[0:t] used
bad=0;cnt=0
for _ in range(12000):
    l=random.choice([2,3,4]); 
    u0=[0,1]*random.randint(1,4) if l==2 else [0,1,2,1]*random.randint(1,2)
    d=random.randint(1,3);K=random.randint(2,3);b=lambda j:d+j*(l+d)
    W=[random.randrange(0,b(K)+4*d) for _ in range(random.randint(50,190))]
    vis=[(random.randrange(K),random.randint(1,2)) for _ in range(random.randint(1,3))]
    walk=[];pos=0
    def go(q):
        global pos
        while pos!=q: walk.append(pos); pos+= 1 if q>pos else -1
    for j,a_ in vis:
        go(b(j)); walk+=[b(j)+x for x in u0*a_]; pos=b(j)+1
        if walk[-1]!=b(j)+1: raise SystemExit("bad walk")
        # next letter must differ by one from walk[-1]
        pos=b(j)+1; last=len(walk); 
        walk.pop()
    walk.append(pos); go(1); 
    if walk[-1]!=1: walk.append(1)
    walk=[x for i,x in enumerate(walk) if i==0 or x!=walk[i-1]]
    assert walk[0]==0 and walk[-1]==1 and all(abs(x-y)==1 for x,y in zip(walk,walk[1:])) and max(walk)<b(K) and min(walk)>=0
    s=random.randint(-2,4); t=random.randrange(len(W)//2); q=s//d
    e=greedy(W,walk,s,t)
    if e is None: continue
    tau=t;ok=True
    # exact best consumption constant X for this host and this inner walk
    Xv=min(sum(1 for z in W[t0:g] if s1<=z<s1+l) for s1 in range(-3,max(W)+3) for t0 in range(len(W)) for g in [greedy(W,u0,s1,t0)] if g is not None)
    for j,a_ in vis:
        c=0
        while c<a_*Xv and tau<len(W):
            c+= q*d+b(j)<=W[tau]<q*d+b(j)+l+d; tau+=1
        if c<a_*Xv: ok=False
    cnt+=1; bad+= (not ok) or tau>e
print("clock comparison cases:",cnt,"failures:",bad,"OK" if bad==0 and cnt>50 else "FAIL")

# --- Section 4 numerical constants
import math
C=10**7; ok=True
for a in [C,2*C,10**8,10**10,10**15,10**30]:
    up=6*math.log(a)+2
    ok&= a*a>=7*up**6 and math.log(1+80*a)+2*a<3*a*(1-1e-9) and up<a/2
for a in [7,8,20,1000,C]:
    e=Fraction(1,a); L=(1+e)*(a+1)/2+2
    ok&= Fraction(a,2)<=L<=a
    ok&= (1-2*e)/((1+e)*(1+2*e)*(1+6*e+e*e))>=1-11*e
print("constants:","OK" if ok else "FAIL")
