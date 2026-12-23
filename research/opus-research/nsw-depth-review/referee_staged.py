"""Independent check of Section 4 (referee): F by LP duality in one scalar variable,
 F(t,th)=min_p [ p + sum_i th_i max_k ( f_k(e_i) - p t_k/t ) ]  (p = slope times t), minimum at a breakpoint; exact up to rounding.
Checks: stage masses, masses of the d+1 covering halfspaces, bounds f_j<=F<=f_j+delta*b, midpoint convexity of g (random)."""
import numpy as np, math, itertools
rng=np.random.default_rng(0)
class Staged:
    def __init__(s,d,A,N):
        s.d,s.A,s.N=d,A,N; I=np.eye(d)
        s.f=np.array([[min(k,d)*A+A*I[min(k,d)-1,i] for i in range(d)] for k in range(1,d+3)])     # f_k(e_i)
        # ell_j=int_Delta exp f_j ; simplex measure normalised so that |Delta|=1/(d-1)!
        # int exp(A th_1) over Delta = int_0^1 e^{A u}(1-u)^{d-2}/(d-2)! du
        x,w=np.polynomial.legendre.leggauss(60); v=(x+1)/2*min(1,60/A); w=w/2*min(1,60/A)
        J=(np.exp(-A*v)*v**(d-2)/math.factorial(d-2)*w).sum()                                     # times e^A
        s.logell=np.array([min(k,d)*A+A+math.log(J) for k in range(1,d+3)])
        s.len=N*np.exp(s.logell[d]-s.logell[:d+1])       # N measured in units ell_d (as only N/ell_j matters)
        s.lt=np.r_[-np.inf,0,np.cumsum(s.len[1:])]       # log t_1..t_{d+2}
        s.leps=-s.len[0]
    def rel(s,j):    # log t_k - log t_j as signed sums of stage lengths (no cancellation of huge numbers)
        L=np.r_[0,s.len[1:]]; return np.array([-np.inf]+[0. if k==j else (L[j:k].sum() if k>j else -L[k:j].sum()) for k in range(1,s.d+2)])
    def F(s,lt,th,D=None):  # vectorised: lt (n,), th (n,d); D = log t_k - lt if given
        q=np.exp(np.minimum(s.lt[None,:]-lt[:,None] if D is None else np.repeat(D[None,:],len(th),0),690)); lt=np.zeros(len(th)) if D is not None else lt                                         # t_k/t
        best=np.full(len(lt),np.inf); K=len(s.lt)
        for k,l in itertools.combinations(range(K),2):
            for i in range(s.d):
                with np.errstate(all='ignore'): p=(s.f[l,i]-s.f[k,i])/(q[:,l]-q[:,k])
                ok=np.isfinite(p); p=np.where(ok,p,0)
                m=(s.f[None,:,:]-(p[:,None]*q)[:,:,None]).max(1)
                val=p+(th*m).sum(1); best=np.where(ok,np.minimum(best,val),best)
        return best
def simplex_nodes(d,A):
    g,w=np.polynomial.legendre.leggauss(5)
    br=sorted({0,.5/A,1/A,2/A,4/A,8/A,.25,.5,1-8/A,1-4/A,1-2/A,1-1/A,1-.5/A,1}); br=[b for b in br if 0<=b<=1]
    u=np.concatenate([(a+b)/2+(b-a)/2*g for a,b in zip(br,br[1:])]); wu=np.concatenate([(b-a)/2*w for a,b in zip(br,br[1:])])
    if d==2: return np.c_[u,1-u],wu
    P=np.array([[x,(1-x)*y,(1-x)*(1-y)] for x in u for y in u]); W=np.array([a*b*(1-x) for x,a in zip(u,wu) for b in wu]); return P,W
def run(d,A,N):
    s=Staged(d,A,N); TH,WT=simplex_nodes(d,A); ends=np.r_[s.leps,s.lt[1:]]; ref=s.logell[d]
    st=np.zeros(d+1); H=np.zeros(d+1); lR=s.lt[d]; viol=0.
    for j in range(d+1):
        L=ends[j+1]-ends[j]; c=[0,.25,.5,1,2,4,8,16,32,64,128]; c=[x for x in c if x<L/2]
        # points are (anchor slice, offset): stage 1 (j=0) anchored at t_2 on both sides (its start has no slice)
        for side in (0,1):
            for a,b in zip(c,c[1:]+[L/2]):
                for x,wx in zip(*np.polynomial.legendre.leggauss(4)):
                    off=(a+b)/2+(b-a)/2*x
                    if side==0: R0=s.rel(j) if j>0 else s.rel(1)+L; D=R0-off          # start of stage + off
                    else: D=s.rel(j+1)+off                                                 # end of stage - off
                    Fv=s.F(None,TH,D); fj=TH@s.f[j]; dl=math.exp(max(-D[j+1],-700))
                    viol=max(viol,(fj-Fv).max(),(Fv-fj-dl*(d+1)*A).max())
                    m=np.exp(Fv-ref)*WT*wx*(b-a)/2; st[j]+=m.sum()
                    if j==d: H[0]+=m.sum()
                    rr=(1+math.exp(min(-D[d],700)))/(2*d)                                   # (1+t/t_{d+1})/(2d)
                    for i in range(d): H[i+1]+=m[TH[:,i]>=rr].sum()
    T=st.sum(); print(f"d={d} A={A} N={N}: stages {np.round(st/T,4)} halfspaces {np.round(H/T,4)} max {H.max()/T:.4f} vs 1/(d+1)={1/(d+1):.4f}; violation of f_j<=F<=f_j+delta b: {viol:.1e}",flush=True)
def convex(d,A,N,n=20000):
    s=Staged(d,A,N); lo,hi=s.leps,s.lt[-1]
    def g(x):
        r=x.sum(1); return np.log(r)-s.F(-np.log(r),x/r[:,None])/d        # log g
    def samp():
        r=np.exp(-rng.uniform(lo,hi,n)); th=rng.dirichlet(np.ones(d)*.6,n); return r[:,None]*th
    x,y=samp(),samp(); l=rng.random((n,1)); z=l*x+(1-l)*y
    gx,gy,gz=np.exp(g(x)),np.exp(g(y)),np.exp(g(z)); r=(gz-l[:,0]*gx-(1-l[:,0])*gy)/gz
    print(f"convexity of g, d={d} A={A} N={N} log-range [{lo:.1f},{hi:.1f}]: max relative violation {r.max():.1e} ({n} random triples)",flush=True)
convex(2,1.,1.); convex(2,3.,.5); convex(3,1.,.7); convex(3,2.,.3)
for A,N in ((8,50),(20,400),(40,4000)): run(2,A,N)
for A,N in ((10,100),(25,800),(60,6000)): run(3,A,N)
