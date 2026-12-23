"""Second referee, R^3.  Independent evaluation of the mode-4 problem of gardnerperim.
Substitution t=sqrt(z) sin(alpha) turns the singular integrals into smooth ones; the unknown is a Chebyshev series in x(t)=asinh(bt)/asinh(b tmax).
(1) N_theta from the null space (SVD) of the discretised equation; 2x2 determinant D_theta.
(2) the full operator in mode m on s in (0,1): kernel detected by the sign of a determinant with NO reduction."""
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
from numpy.polynomial.chebyshev import chebvander
PI=np.pi
class Family:              # q_theta(omega)=1-theta w^4 exp(-(w/beta)^6), body A K[1/q], A=diag(1,1,a)
    def __init__(s,a,theta,beta=0.2,pw=6): s.a,s.th,s.b,s.pw=a,theta,beta,pw   # cutoff exp(-(w/beta)^pw)
    def qp(s,w):           # q,q',q'' in omega, by explicit formulas
        th,b,pw=s.th,s.b,s.pw; E=np.exp(-(w/b)**pw); g=w**4*E
        L=4/w-pw*w**(pw-1)/b**pw; g1=g*L; g2=g*(L*L-4/w**2-pw*(pw-1)*w**(pw-2)/b**pw)
        return 1-th*g,-th*g1,-th*g2
    def weight(s,ss,t):    # B/J^2 on the great circle nu^perp, nu_3=ss, at w_3=t
        w=np.arcsin(np.minimum(t,1)); w=np.maximum(w,1e-9); q,p,pp=s.qp(w)
        mu=q+pp; lam=q-p*np.tan(w); co2=1-t*t; e=1-ss*ss-t*t; x=np.clip(e/co2,0,1); c=s.a**2-1
        return q*(mu*x+lam*(1-x))/(q*q+p*p*x+c*x*co2*lam**2)**1.5
def Tm(m,C): return np.cos(m*np.arccos(np.clip(C,-1,1)))
def nodes(a,L,n=16):       # composite Gauss on alpha in (0,pi/2), graded towards both ends at scale 1/a
    h=PI/2; pts=[0]+[h*2.0**-k for k in range(int(np.log2(a))+5,0,-1)]
    left=np.array(pts); br=np.concatenate([left/1.0,h-left[::-1][1:]]) ; br=np.unique(np.round(br,15))
    x,wt=leggauss(n); A=[];W=[]
    for u,v in zip(br[:-1],br[1:]): A.append((u+v)/2+(v-u)/2*x);W.append((v-u)/2*wt)
    return np.concatenate(A),np.concatenate(W)
def basis(t,n,b,tmax):     # even functions of t: T_{2k}(x(t))
    x=np.arcsinh(b*t)/np.arcsinh(b*tmax); return chebvander(np.clip(2*x*x-1,-1,1).ravel(),n-1).reshape(t.shape+(n,))
def rows(F,m,zz,n,b,tmax,deg=0,q=16):
    al,wt=nodes(F.a,0,q); out=[]
    for z in zz:
        ss=np.sqrt(max(1-z,0)); t=np.sqrt(z)*np.sin(al)
        C=ss*t/np.sqrt((1-ss*ss)*(1-t*t)); K=F.weight(ss,t)*Tm(m,C)*(1-t*t)**(deg/2)
        out.append((K*wt)@basis(t,n,b,tmax))
    return np.array(out)
def reduced(a,theta,beta=0.2,n=44,q=16,verbose=False):
    tau=np.sqrt(.5); b=a
    def N(F):
        yy=(np.arange(3*n)+.5)/(3*n); zz=np.sinh(np.arcsinh(b*tau)*np.sin(PI/2*yy))**2/b**2
        M=rows(F,4,zz,n,b,tau,0,q); M/= (zz/(zz+1/a**2))[:,None]**1   # mild row scaling
        U,S,V=np.linalg.svd(M); V=V[-2:]
        # normalise by (psi(0), psi''(0)/a^2)
        h=1e-3/a; P=basis(np.array([0,h,2*h]),n,b,tau)@V.T
        d2=(-P[2]+16*P[1]-15*P[0])/(6*h*h)/a**2
        G=np.array([P[0],d2]); return np.linalg.solve(G.T,V) , S[-4:]   # rows: basis with G=identity
    F=Family(a,theta,beta); F0=Family(a,0,beta)
    v,S=N(F); v0,S0=N(F0)
    x,w=leggauss(16); br=np.concatenate([[0],tau*2.0**-np.arange(int(np.log2(a))+6,-1,-1)]); tt=[];ww=[]
    for u,vv in zip(br[:-1],br[1:]): tt.append((u+vv)/2+(vv-u)/2*x);ww.append((vv-u)/2*w)
    # integrate over s in (0,tau), t in (0,tau): singular at the corner s=t=tau -> grade towards tau also
    br2=np.unique(np.concatenate([br[:-1],tau-br[1:][::-1]+0,[tau]])); br2=br2[(br2>=0)&(br2<=tau)]; tt=[];ww=[]
    for u,vv in zip(br2[:-1],br2[1:]): tt.append((u+vv)/2+(vv-u)/2*x);ww.append((vv-u)/2*w)
    t=np.concatenate(tt);w=np.concatenate(ww)
    s,T=np.meshgrid(t,t,indexing='ij'); e=1-s*s-T*T
    K=F.weight(s,T)*Tm(4,s*T/np.sqrt((1-s*s)*(1-T*T)))/np.sqrt(e)
    B=basis(t,n,b,tau); D=(v0@B.T*w)@K@(w[:,None]*(B@v.T))
    if verbose: print('   sing.values',S/S[-3])
    return D
def full(F,m,n,b):         # full operator, unknown (1-t^2)^{m/2} P, rows scaled by (1-s^2)^{-m/2}
    k=(np.arange(n)+.5)/n; z=(np.sinh(np.arcsinh(b)*np.sin(PI*k/2))/b)**2   # features at t~1/a appear at sqrt(1-s^2)~1/a
    M=rows(F,m,z,n,b,1.0,m); return M/(z**(m/2)*(z+1/b**2)**(-m/2))[:,None],np.sqrt(1-z)
if __name__=='__main__':
    print('normalised a^4 D/D11^2 ; basis psi(0)=1,psi"(0)=0 and psi(0)=0,psi"(0)=a^2')
    for a in (40,80,160):
        r=[]
        for th in (0,.25,.5,.75,1):
            D=reduced(a,th); r.append(np.linalg.det(D)*a**4/D[0,0]**2)
        print(a,np.round(r,4),flush=True)
    for n,q in((36,16),(52,20)): print('a=160 resolution',n,q,[round(np.linalg.det(D)*160**4/D[0,0]**2,4) for D in (reduced(160,th,n=n,q=q) for th in(0,.5,1))])
