# Independent floating-point sanity check of exact covering radii: sample many points x, compute
# phi(x)=min_z gauge(x-z) numerically, and compare the sampled maximum with the exact value.
# The sampled maximum must never exceed the exact value (up to 1e-9) and should come close to it.
import sys, itertools, numpy as np
from poly import facets, lattice_points
def phi_max(pts, nsamp=20000, seed=0):
    F,verts=facets(pts); _,ip=lattice_points(verts,F); p=np.array(ip[0],float); d=len(p)
    U=np.array([f[0] for f in F],float); B=U@p+np.array([f[1] for f in F],float)
    P=np.array(verts,float)-p
    R=int(np.ceil(d/2*np.abs(P).max()))+1
    Z=np.array(list(itertools.product(range(-R,R+1),repeat=d)),float)
    rng=np.random.default_rng(seed); X=rng.random((nsamp,d)); best=0.0
    for i in range(0,nsamp,200):
        Y=X[i:i+200,None,:]-Z[None,:,:]          # (b,|Z|,d)
        g=(-(Y@U.T)/B).max(axis=2)               # gauge
        best=max(best,g.min(axis=1).max())
    return best
if __name__=="__main__":
    from cmu import mu_c
    import ast
    for line in open(sys.argv[1]):
        pts=ast.literal_eval(line.strip())
        ex=float(mu_c(pts)); fm=phi_max(pts)
        print("exact %.6f sampled %.6f %s"%(ex,fm,"OK" if fm<=ex+1e-9 else "FAIL"),flush=True)
