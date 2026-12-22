"""Independent floating-point check of Section 2 of driftpoints/PROOF.md (not a proof).
Evaluates the curve gamma at random times by its base-9 digits (no grid), folds allowed.
S_n = 3^(m(n)-n).  l = 3^m(n) is the local amplitude L.  Times are 63-bit-safe: 19 base-9 digits.
 near(n) = E 1{|u-u'|<=h} exp(-|dg|^2/(6h)) / h       predicted order l^-2      (2.3)
 far(n)  = same on h/9<|u-u'|<=h                      predicted order l^-3 away from folds
Two-arm cost per scale = near*far, predicted l^-5.
Competitor: planar arm with independent Gaussian increments of variance l^2|w| (closed form), order l^-2.
Run: python -I cost_check.py      (numpy; a few minutes, < 600 MB)"""
import numpy as np
rng=np.random.default_rng(12345)
D=19
Pd=np.array([[1,1],[-1,1],[1,1],[1,-1],[-1,-1],[1,-1],[1,1],[-1,1],[1,1]],float)
Ps=np.vstack([[0,0],np.cumsum(Pd,0)[:-1]])/3
Pd3=Pd/3
Fd=np.array([[(-1)**k]*2 for k in range(9)],float)
Fs=np.vstack([[0,0],np.cumsum(Fd,0)[:-1]])
def gamma(k,folds):
    """k integer in [0,9^D): point of gamma at time k/9^D (entrance of the level-D cell)."""
    x=np.zeros((k.size,2)); v=np.ones((k.size,2))
    for n in range(1,D+1):
        q=9**(D-n); d=k//q; k=k-d*q
        if n in folds: x+=v*Fs[d]; v=v*Fd[d]
        else: x+=v*Ps[d]; v=v*Pd3[d]
    return x
def cost(n,folds,N,far,batch=500000):
    h=9**(D-n); s=0.;s2=0.;m=0
    while m<N:
        u=rng.integers(h,9**D-h,batch)
        lo=h//9 if far else 0
        w=rng.integers(lo+1,h+1,batch)*rng.choice([-1,1],batch)
        x=gamma(u,folds)-gamma(u+w,folds)
        e=np.exp(-(x*x).sum(1)*9.0**n/6)
        s+=e.sum(); s2+=(e*e).sum(); m+=batch
    a=s/m; return a,((s2/m-a*a)/m)**.5
if __name__=="__main__":
    # displacement and tiling identities
    assert np.allclose(Pd.sum(0),3) and np.allclose(Fd.sum(0),1)
    print("Folds at levels 2,4,..,2k; test scale n=2k+3; amplitude l=3^k")
    for k,N in ((0,2e6),(1,4e6),(2,1e7),(3,3e7),(4,6e7)):
        l=3**k
        # modulus m(n)<=n/2 respected: folds on every other level 2,4,..,2k ; test scale 2k+3
        f=set(range(2,2*k+1,2)); n=2*k+3
        a,da=cost(n,f,min(N,4e6),False); b,db=cost(n,f,N,True)
        print("l=%3d near*l^2=%.3f+-%.3f  far*l^3=%.2f+-%.2f  far*l^2=%.3f  product*l^5=%.1f"%(l,a*l**2,da*l**2,b*l**3,db*l**3,b*l**2,a*b*l**5),flush=True)
        y=(np.arange(100000)+.5)/100000*(8/9)+1/9        # y=|w|/h in (1/9,1]
        c=(1/(1+l*l*y/3)).mean()*8/9
        print("       independent increments: far*l^2=%.3f  far*l^3=%.2f"%(c*l**2,c*l**3))
