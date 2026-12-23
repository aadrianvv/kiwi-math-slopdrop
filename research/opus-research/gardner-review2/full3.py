"""Second referee, R^3: the FULL operator (no 2x2 reduction) in azimuthal mode m.
Basis (1-t^2)^{m/2} T_k(x), x=(asinh(b t)^2-asinh(b r)^2)/asinh(b)^2, r=sqrt(1-t^2): analytic in t^2, resolves the scale 1/a at equator and pole."""
import numpy as np, sys
from lin3 import Family,Tm,nodes,PI
from scipy.optimize import brentq
def xmap(t2,b):
    return (np.arcsinh(b*np.sqrt(t2))**2-np.arcsinh(b*np.sqrt(1-t2))**2)/np.arcsinh(b)**2
def colloc(n,b):
    xs=np.cos(PI*(np.arange(n)+.5)/n); return np.array([brentq(lambda z:xmap(z,b)-x,0,1,xtol=1e-17,rtol=1e-14) for x in xs])
def fullop(F,m,n,b,q=16,zz=None):
    al,wt=nodes(max(F.a,8),0,q); zz=colloc(n,b) if zz is None else zz; M=[]
    for z in zz:
        t=np.sqrt(z)*np.sin(al); s2=1-z; t2=t*t; e=z*np.cos(al)**2; r2=e+s2*1.0; r2=1-t2
        C=np.sqrt(s2*t2/(z*r2)); K=F.weight2(s2,t,e)*Tm(m,C)*(r2/z)**(m/2)*wt if hasattr(F,'weight2') else F.weight(np.sqrt(s2),t)*Tm(m,C)*r2**(m/2)*wt
        x=np.clip(xmap(t2,b),-1,1); M.append(K@np.cos(np.arccos(x)[:,None]*np.arange(n)))
    M=np.array(M); scale=(zz/(zz+1/b**2))**(m/2); return M/scale[:,None],zz
class Barrel(Family):
    """gauge of r^2+m z^2+(1-m) z^4=1, then stretched by a"""
    def __init__(s,a,m): s.a,s.m=a,m
    def qp(s,w):
        m=s.m; s2=np.sin(w)**2; al=1-(1-m)*s2; be=(1-m)*s2**2; S2=np.sin(2*w); C2=np.cos(2*w)
        d=np.sqrt(al*al+4*be); Q=(al+d)/2; al1=-(1-m)*S2; al2=-2*(1-m)*C2; be1=(1-m)*2*s2*S2; be2=(1-m)*(2*S2**2+4*s2*C2)
        Q1=(al1*Q+be1)/d; Q2=(al2*Q+al1*Q1+be2-(2*Q1-al1)*Q1)/d; q=np.sqrt(Q); p=Q1/(2*q); return q,p,(Q2/2-p*p)/q
def info(F,m,n,b):
    M=fullop(F,m,n,b)[0]; R=fullop(Family(1.0000001,0),m,n,b)[0]; A=np.linalg.solve(R,M)
    sg,_=np.linalg.slogdet(A); sv=np.linalg.svd(M/np.linalg.norm(M,axis=0),compute_uv=0); return sg,sv[-1],sv[-2]
if __name__=='__main__':
    print('barrel m=.05: sign det(R^-1 T_B) in modes 0,2,4,6,8; last two singular values in mode 4')
    for a in (3,6,9,12,15,18,24):
        F=Barrel(a,.05); print(a,[[int(info(F,m,n,a)[0]) for m in(0,2,4,6,8)] for n in(24,36,48)],info(F,4,36,a)[1:],flush=True)
    print('family q=1-theta w^4 exp(-(w/.2)^6), a=40, mode 4 (reduced determinant changes sign at theta=0.62)')
    for n in(40,52,64): print(n,[(th,int(info(Family(40,th),4,n,40)[0])) for th in(0,.4,.55,.6,.64,.75,1)],flush=True)
