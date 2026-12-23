"""Floating-point check of the staged construction (Theorem 3) for d=2: masses of the three covering halfspaces
H_0={r<=R}, H_j={x_j>=(r+R)/(2d)} for the convex measure r^-d exp F(1/r,x/r). F evaluated by linear programming."""
import numpy as np, math
from scipy.optimize import linprog
d=2; V=np.eye(d)
def f(k,A): kk=min(k,d); return [kk*A+A*(i==kk-1) for i in range(d)]   # vertex values, slices k=1..d+2
def run(A,N):
    # slice lengths in s=log t: N/l_k ; slice positions s_1=-inf (t=0), s_2=0,...
    ell=[math.exp(min(k,d)*A)*(math.exp(A)-1)/A for k in range(1,d+2)]
    scale=ell[-1]                       # measure lengths in units making the last stages have length N
    Len=[N*scale/l for l in ell]
    s=[None,0.]
    for k in range(1,d+1): s.append(s[-1]+Len[k])
    smin=-Len[0]
    def F(st,th):
        c=[];Aeq=[[] for _ in range(d+1)]
        for k in range(1,d+3):
            sk=s[k-1]
            for i in range(d):
                # variable: lambda if t_k<=t, else lambda*t_k/t
                if sk is None or sk<=st:
                    w=1.; tt=0. if sk is None else math.exp(sk-st)
                else: w=math.exp(st-sk); tt=1.
                c.append(-f(k,A)[i]*w); Aeq[0].append(tt)
                for j in range(d): Aeq[1+j].append(w*(i==j))
        r=linprog(c,A_eq=Aeq,b_eq=[1.]+list(th),bounds=(0,None),method='highs'); assert r.status==0,r.message
        return -r.fun
    # theta quadrature: graded nodes near both ends
    g,wg=np.polynomial.legendre.leggauss(6)
    br=[0,1/A,2/A,4/A,.25,.5,.75,1-4/A,1-2/A,1-1/A,1]; br=sorted(set(br))
    TH=[(a+b)/2+(b-a)/2*x for a,b in zip(br,br[1:]) for x in g]; WT=[(b-a)/2*w for a,b in zip(br,br[1:]) for w in wg]
    sR=s[d]; masses=np.zeros(d+1); tot=0.; stage=np.zeros(d+1)
    ends=[smin]+s[1:]
    for k in range(d+1):
        L=ends[k+1]-ends[k]; cuts=[0,.5,1,2,4,8,16,32,64]; cuts=[c for c in cuts if c<L/2]
        pts=sorted(set([ends[k]+c for c in cuts]+[ends[k+1]-c for c in cuts]))
        for a,b in zip(pts,pts[1:]):
            for x,w in zip(*np.polynomial.legendre.leggauss(3)):
                st=(a+b)/2+(b-a)/2*x
                for th,wt in zip(TH,WT):
                    v=math.exp(F(st,(th,1-th))-d*A-A)*w*(b-a)/2*wt; tot+=v; stage[k]+=v
                    if st>=sR: masses[0]+=v            # r<=R
                    q=(1+math.exp(min(700,st-sR)))/(2*d) # (r+R)/(2d r)
                    if th>=q: masses[1]+=v
                    if 1-th>=q: masses[2]+=v
    print(f"A={A} N={N}: stage masses {np.round(stage/tot,4)}  P(H_0),P(H_1),P(H_2) = {np.round(masses/tot,4)}  => Pi(P) <= {max(masses/tot):.4f}  (1/(d+1)={1/(d+1):.4f})",flush=True)
run(8,50); run(20,400); run(40,4000)
