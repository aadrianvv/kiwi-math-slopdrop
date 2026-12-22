# evaluate the solved pair on random planes with a finer rule; effect of shifting a; volumes of the two bodies (non-congruence)
import sys
from core4 import *
z=np.load(sys.argv[1]); p=fam(.015,14); mo={}
for m,l in zip(z['mm'],z['ell']): mo[int(m)]=mo.get(int(m),0)+1
c=z['c']; rng=np.random.default_rng(11)
for da in (0,.01):
    a=float(z['a'])+da; D=[];mc=9
    for i in range(40):
        nu=rng.normal(size=4)*np.array([1,1,1,rng.choice([.03,.3,1,4])]); nu[0]=np.hypot(nu[0],nu[1]);nu[1]=0
        S=Sec(nu,a,240,24); g=np.einsum('kbn,b->kn',basis(S.s,S.t,mo),c);q=p.jet(S.s,S.t);A=S.val(q+g);mc=min(mc,*S.mincurv);B=S.val(q-g);mc=min(mc,*S.mincurv);D.append(abs(A-B)/A)
    print("a=%.10f max rel diff of V1, 40 random planes: %.1e  min(tr,det) of restricted Hessian %.4f"%(a,max(D),mc))
x,w=leggauss(200);y,v=leggauss(60);T,M=np.meshgrid(x,y,indexing='ij');W=np.outer(w*np.sqrt(1-x*x),v).ravel();T=T.ravel();M=M.ravel()
b=basis(np.sqrt(1-T*T)*M,T,mo)[0];f=c@b;q=p.jet(T,T)[0];V=[W@(q+s*f)**-4. for s in (1,-1)];print("sup|f|=%.2e  volume ratio-1 = %.3e"%(abs(f).max(),V[0]/V[1]-1), "min gauge %.3f max %.3f"%(q.min(),q.max()))
