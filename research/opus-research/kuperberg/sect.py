from n3s import *
from scipy.spatial import ConvexHull
def F3(V): q=mom(V); return (q[2]+q[4])/10
def FL(U): q=mom(U); return (16/3*q[2]+2*q[4])/10
def dual(V): return wt(np.vstack([V,-V]))[0]
def section(V):  # K∩{x3=0} = polar of projection of K° 
    W=dual(V)[:,:2]; return dual(W[ConvexHull(W).vertices])
def refl(V): return np.vstack([V,V*[1,1,-1]])
def unc(V): return np.vstack([V*[a,b,1] for a in(1,-1) for b in(1,-1)])
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]))
    for name,m in (('general',lambda V:V),('reflection',refl),('unconditional',unc)):
        ratio=lambda V:F3(m(V))/FL(section(m(V)))
        for k in (3,4,5,6):
            for tr in range(3):
                V=rng.normal(size=(k,3)); 
                try: b=ratio(V)
                except Exception: continue
                s=.3
                for it in range(1500):
                    W=V+s*rng.normal(size=V.shape)*(rng.random((k,1))<.5)
                    try: g=ratio(W)
                    except Exception: continue
                    if g>b: V,b=W,g; s*=1.2
                    else: s*=.985
                    if s<1e-6: break
                print(name,k,b,F3(m(V)),flush=True)
