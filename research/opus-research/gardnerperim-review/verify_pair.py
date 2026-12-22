"""Stand-alone double-precision check of the numerical pair in pair.txt (floating point, not a proof).
K_pm = diag(1,1,a) { r w : 0<=r<=(1 +- g(w))/q(w3) }, q even polynomial in w3 with q+q''=const*(0.02+w3^28), q(0)=1.
Perimeters by FFT differentiation of the 3-D curve; no linearisation, no formula from PROOF.md."""
import numpy as np, os
from math import lgamma
from scipy.special import lpmv
rows=np.loadtxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),"pair.txt")); a=1.6028811328407275
K=14; A=[0.]*(K+2)
for k in range(K,-1,-1): A[k]=((1. if k==K else .02 if k==0 else 0.)-(2*k+2)*(2*k+1)*A[k+1])/(1-4*k*k)
A=np.array(A[:K+1])/A[0]
def rho(w,sg):
    t=w[2]; ph=np.arctan2(w[1],w[0]); g=0
    for m,l,c in rows:
        m,l=int(m),int(l); g=g+c*np.exp(.5*(np.log((2*l+1)/2)+lgamma(l-m+1)-lgamma(l+m+1)))*lpmv(m,l,t)*np.cos(m*ph)
    return (1+sg*g)/np.polyval(A[::-1],t*t), g
n=512; th=2*np.pi*np.arange(n)/n; fr=np.fft.fftfreq(n,1/n); rng=np.random.default_rng(7); D=[];G=0;kap=9
for _ in range(200):
    nu=rng.normal(size=3); nu[2]*=rng.choice([1,.2,8]); nu/=np.linalg.norm(nu)
    e=np.linalg.svd(nu[None])[2][1:]; w=e[0][:,None]*np.cos(th)+e[1][:,None]*np.sin(th); L=[]
    for sg in (1,-1):
        r,g=rho(w,sg); x=w*r*np.array([1,1,a])[:,None]; X=np.fft.fft(x); d1=np.fft.ifft(1j*fr*X).real; d2=np.fft.ifft(-fr**2*X).real
        L.append(np.linalg.norm(d1,axis=0).sum()*2*np.pi/n); G=max(G,abs(g).max())
        cr=np.cross(d1.T,d2.T); cr=cr@np.cross(x[:,0],d1[:,0]); kap=min(kap,cr.min()/np.linalg.norm(np.cross(x[:,0],d1[:,0])))
    D.append(abs(L[0]-L[1])/L[0])
print("max relative difference of perimeters over 200 random planes: %.2e"%max(D))
print("max |g| seen: %.3e   (radial functions differ by up to 2|g|)"%G); print("min of x' x x'' over all sections (positive = convex sections): %.4f"%kap)
