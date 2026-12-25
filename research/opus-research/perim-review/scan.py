# random triangles with D actually 1: max of p-U(r) with my edge-length LP, dense random + local refinement
import numpy as np,time
from opt import lp,U,S,Iso
rng=np.random.default_rng(11)
def val(r,A,B,N):
    if min(A,B,np.pi-A-B)<.02 : return -9,0
    p,(D,v)=lp(r,[0,np.pi-A,2*np.pi-A-B],N); return p-U(min(.5,r/D)),D
t0=time.time()
for r in [.06,.12,.2,.25,.2637,.268,.28,.2886,.29,.30,.32,.35,.38,.41,.42265,.46]:
    L=[]
    for _ in range(400):
        A=rng.uniform(.04,1.047); B=rng.uniform(A,(np.pi-A)/2); 
        if .5*(1/np.tan(A/2)+1/np.tan(B/2))*2*r<1.0: continue   # l3<1: elementary case 5.1
        e,D=val(r,A,B,36); L.append((e,A,B,D))
    if not L: print(r,'none'); continue
    L.sort(reverse=True); e,A,B,D=L[0]; b=(val(r,A,B,120)[0],A,B); s=.05
    for k in range(60):
        a=b[1]+rng.normal()*s; c=b[2]+rng.normal()*s; l=np.sort([a,c,np.pi-a-c])
        if r*(1/np.tan(l[0]/2)+1/np.tan(l[1]/2))<1.0: continue
        q=val(r,a,c,120)[0]
        if q>b[0]: b=(q,a,c)
        else: s*=.95
    f=val(r,b[1],b[2],240)
    l=np.sort([b[1],b[2],np.pi-b[1]-b[2]])
    print("r=%.5f U=%.6f best triangle p-U: N=120 %+.2e, N=240 %+.2e angles %s D=%.6f (%d T) t=%.0f"%(r,U(r),b[0],f[0],l.round(3),f[1],len(L),time.time()-t0),flush=True)
