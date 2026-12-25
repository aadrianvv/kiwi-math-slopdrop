import numpy as np, subprocess
from opt import lp,U
import mpmath as mp, math
rng=np.random.default_rng(3); P=[]
while len(P)<500:
    m='AB'[len(P)%2]; r=rng.uniform(.2887,.38) if m=='A' else rng.uniform(.08,.2886)
    A=rng.uniform(.1,1.047);B=rng.uniform(A,(np.pi-A)/2);t1,t2=np.tan(A/2),np.tan(B/2)
    if r*(1/t1+1/t2)<1.001: continue
    P.append((m,r,t1,t2,A,B))
inp="".join("%s %.17g %.17g %.17g 1e-9\n"%p[:4] for p in P)
out=[l.split() for l in subprocess.run(["./pt"],input=inp,capture_output=True,text=True).stdout.splitlines()]
d=[];bad=0
for p,o in zip(P,out):
    v,(D,_)=lp(p[1],[0,np.pi-p[4],2*np.pi-p[4]-p[5]],120); v/=D; e=float(o[0])-v; d.append(e); 
    # centred claims max p < U - slack
    if o[1]=='1' and v>U(p[1]): bad+=1
d=np.array(d); print("engine bound - inner LP: min %.2e median %.2e max %.2e; below LP: %d of %d; centred contradictions %d"%(d.min(),np.median(d),d.max(),(d<0).sum(),len(d),bad))
mp.mp.prec=160
for nm,f,g,lo,hi in (("sin",math.sin,mp.sin,0,3.1415),("cos",math.cos,mp.cos,0,3.1415),("atan",math.atan,mp.atan,0,3),("acos",math.acos,mp.acos,0,1)):
    w=0
    for x in rng.uniform(lo,hi,40000):
        x=float(x);y=f(x);w=max(w,abs(float((mp.mpf(y)-g(mp.mpf(x)))/math.ulp(y))))
    print("libm %s max error %.3f ulp on 40000 random points"%(nm,w))
