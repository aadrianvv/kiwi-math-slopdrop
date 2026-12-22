from lin4 import *
from scipy.optimize import brentq
for p,m0,lo,hi in ((14,.015,1.45,1.65),(18,.015,1.2,1.4),(14,.02,1.55,1.8)):
    for J,nt in ((24,90),(32,120),(40,140)):
        L=Lin(4,J,nt,10); f=lambda a:(lambda r:r[0]*r[1])(L.sm(fam(m0,p),a)); a=brentq(f,lo,hi,xtol=1e-10); r=L.sm(fam(m0,p),a); d=(f(a+.01)-f(a-.01))/.02
        print(p,m0,J,"a0=%.9f s1=%.1e s2=%.1e s_max=%.1e slope=%.1e"%(a,*r[1:],d),flush=True)
