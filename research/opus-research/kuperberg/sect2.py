from sect import *
perm=[[0,1,2],[1,2,0],[2,0,1]]
def secs(V): return [FL(section(V[:,p])) for p in perm]
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]))
    for nm,ag in (('max',max),('mean',np.mean)):
        def ratio(V):
            V=V/np.abs(V).max(0); U=unc(V)
            a=F3(U); b=F3(dual(U))
            if abs(a-b)>1e-6*a: return 0
            return a/ag(secs(U))
        for k in (2,3,4,5):
            for tr in range(3):
                V=rng.normal(size=(k,3))*rng.random((k,3))**2
                try: b=ratio(V)
                except Exception: continue
                s=.3
                for it in range(500):
                    W=V*np.exp(s*rng.normal(size=V.shape))
                    if rng.random()<.1: W[rng.integers(k),rng.integers(3)]=0
                    try: g=ratio(W)
                    except Exception: continue
                    if g>b: V,b=W,g; s*=1.2
                    else: s*=.97
                    if s<1e-5: break
                V=V/np.abs(V).max(0); U=unc(V)
                print(nm,k,b,F3(U),secs(U),np.round(V,4).tolist(),flush=True)
