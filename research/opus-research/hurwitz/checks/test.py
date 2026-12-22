import sys,time,pickle
from flint import fmpz_poly
LO=int(sys.argv[3]) if len(sys.argv)>3 else 2
D=int(sys.argv[1]);GM=int(sys.argv[2])
T=pickle.load(open(f"T_{D}_{GM}.pkl","rb"))
X=fmpz_poly([0,1]); XX=fmpz_poly([-1,0,1])
R={}
for k,v in T.items():
    if sum(k[1])<2: continue
    q,r=divmod(fmpz_poly(v),XX); assert r==0; R[k]=q
def prim(p):
    c=p.content(); return p if c==0 else fmpz_poly([a//c for a in p.coeffs()])
def interl(P,Q):
    """strict interlacing of opposite-parity P (deg n), Q (deg n+1), positive leading; exact"""
    P=prim(P);Q=prim(Q)
    n=P.degree()
    assert Q.degree()==n+1 and P[n]>0 and Q[n+1]>0
    while n>=1:
        # Q*lc(P)=lc(Q)*x*P - R
        Rm=prim(Q[n+1]*X*P-P[n]*Q)
        if Rm.degree()!=n-1 or Rm[n-1]<=0: return False
        Q,P,n=P,Rm,n-1
    return True
t0=time.time()
bad=0;tot=0
for g in range(GM+1):
    for d in range(2,D):
        for (gg,mu),P in list(R.items()):
            pass
        break
    c=0
    for (gg,mu),P in R.items():
        if gg!=g or sum(mu)>=D or sum(mu)<LO: continue
        for i in range(len(mu)):
            if i and mu[i]==mu[i-1]: continue
            nu=tuple(sorted(mu[:i]+(mu[i]+1,)+mu[i+1:],reverse=True))
            c+=1
            if not interl(P,R[g,nu]):
                bad+=1
                if bad<40: print("FAIL",g,mu,nu)
    print("genus",g,"pairs",c,"bad",bad,time.time()-t0,flush=True)
