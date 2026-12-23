import sys; sys.argv=['x','3']
from d2 import *
# (1) the body solved from the proof's own system, tested by direct slicing of the solid (n=3)
def area(gx,gy,th,Nq=4000):
    q=np.arange(len(gx)); X=lambda u:np.cos(np.outer(u,q))@gx; Y=lambda u:np.sin(np.outer(u,q))@gy
    dX=lambda u:-np.sin(np.outer(u,q))@(q*gx); dY=lambda u:np.cos(np.outer(u,q))@(q*gy)
    nx,ny=np.cos(th),np.sin(th); ends=[]
    for s in (1,-1):
        u=np.array([th+s*a])
        for _ in range(30): u=u-(nx*X(u)+ny*Y(u)-h)/(nx*dX(u)+ny*dY(u))
        ends.append(float((-ny*X(u)+nx*Y(u))[0]))
    lo,hi=min(ends),max(ends); t=np.pi*np.arange(1,Nq+1)/(Nq+1); s=(lo+hi)/2+(hi-lo)/2*np.cos(t)
    x1=h*nx-s*ny; x2=h*ny+s*nx; u=np.arccos(np.clip(x1,-1,1))
    for _ in range(40): 
        d=dX(u); d=np.where(abs(d)<1e-9,-1e-9,d); u=u-np.clip((X(u)-x1)/d,-.05,.05)
    w=np.sqrt(np.maximum(Y(u)**2-x2**2,0)); return 2*np.sum(w*np.sin(t))*np.pi/(Nq+1)*(hi-lo)/2
for eps in (.01,.005):
    z,_=newton(eps,0.); gx,gy=merid(z)
    print("eps",eps,"b0=0: max |A(h)-A(-h)| by slicing:",max(abs(area(gx,gy,t)-area(gx,gy,np.pi-t)) for t in (.3,.6,.8,1.1,1.4)),"| z=0 comparison (first-order body):",max(abs(area(*merid(eps*seed(0.)),t)-area(*merid(eps*seed(0.)),np.pi-t)) for t in (.3,.6,.8,1.1,1.4)))
# (2) large k: Lemma 10
r=P['r']; k=np.arange(5,3_000_000)+lam; phi=(k*a-np.pi*lam/2); c,s=2*np.cos(phi),2*np.sin(phi)/k
for eps in (.01,.005,.001):
    for M0 in (22*8,):
        good=[]; 
        for b0 in np.linspace(0,1,41):
            good.append(bool(np.all(abs(c-(r+eps*b0)*s)[:]*k**2>=2*M0*eps)))
        rat=abs(c-r*s)*k**2/eps; i=np.argsort(rat)[:3]
        print("eps",eps,"2M",2*M0,"fraction of b0 admissible for 5<l<3e6:",np.mean(good),"smallest k^2|d_k|/eps (b0=0):",[(int(i_+5),round(float(rat[i_]),1)) for i_ in i])
