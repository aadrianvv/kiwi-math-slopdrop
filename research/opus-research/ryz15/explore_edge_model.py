"""Floating-point exploration (not a proof). Winding number, along Re(lambda)=x, of the local model of STATUS.md section 5
at a central plane containing opposite edges (d=3). 0 on some x in (-1,0) = no oscillatory instability.
Each triple: (winding, largest phase step, sign of the determinant at Im=0). Run: python explore_edge_model.py (numpy, scipy)"""
import numpy as np, sys, time
from scipy.special import rgamma,gamma
def mk(k,lam):  # int cos^lam cos kt over (-pi/2,pi/2)
    k=np.abs(k)
    return np.pi*gamma(lam+1)*2.**(-lam)*rgamma((lam+k)/2+1)*rgamma((lam-k)/2+1)
np.set_printoptions(linewidth=220,suppress=True)
class V:
    """circle section (or rho), slope function V on circle: rho_s(w,0+)=-rho V(w); V_even>=0"""
    def __init__(s,Vf,N=64,rho=None):
        s.N=N; ph=(np.arange(N)+.5)*2*np.pi/N; v=Vf(ph); h=N//2
        r=np.ones(N) if rho is None else rho(ph)
        k=np.fft.fftfreq(N,1/N)
        rp=np.real(np.fft.ifft(1j*k*np.fft.fft(np.log(r))))
        sq=np.sqrt(1+v*v+rp**2); c=r*v/sq; root=r*sq*r**0  # sqrt(rho^2+|grad rho|^2)=rho*sq
        J=v+np.roll(v,h); s.J=J
        m0=np.where(k==0,np.pi,2*np.sin(k*np.pi/2)/np.where(k==0,1,k)); P=2*np.real(np.fft.ifft(np.fft.fft(root)*m0))
        s.W=2*np.roll(J,-N//4)/P; s.cm=c; s.k=k
        s.F=np.exp(1j*np.outer(ph,k))/np.sqrt(N)
        s.A=s.F.conj().T@(s.W[:,None]*s.F); s.C=s.F.conj().T@(s.cm[:,None]*s.F)
    def M(s,lam): return ((1/(lam*mk(s.k,lam-1)))[:,None]*s.A*mk(s.k,lam)[None,:])@s.C
    def det(s,lam,t=1.): return np.linalg.slogdet(np.eye(s.N)-t*s.M(lam))
    def wind(s,x,t=1.,nus=None):
        # integer winding of det along x+i nu, nu in R
        nus=np.concatenate([[0],np.geomspace(.004,40,90)])if nus is None else nus
        sg=np.array([s.det(x+1j*n,t)[0] for n in nus]); d=np.angle(sg[1:]/sg[:-1])
        tot=np.sum(d)-np.angle(sg[-1]) ; return 2*tot/(2*np.pi), np.abs(d).max(), sg[0].real
if __name__=="__main__":
    xs=(-.95,-.8,-.6,-.4,-.3,-.2,-.1,-.05,.05,.2)
    ed=lambda a,b:(lambda p:np.where(np.abs(np.cos(p))>.6,np.where(np.cos(p)>0,a,b),0.))
    for nm,f in (('full1',lambda p:1+0*p),('sym',ed(5,5)),('asy',ed(5,.5)),('asy0',ed(5,0)),('neg.3',ed(5,-.3)),('neg1.5',ed(5,-1.5)),('neg3',ed(5,-3)),('sm',lambda p:3*(1+1.5*np.cos(p))),('sm3',lambda p:3*(1+1.5*np.cos(3*p)))):
        m=V(f); print(nm,[tuple(np.round(m.wind(x),2)) for x in xs])
