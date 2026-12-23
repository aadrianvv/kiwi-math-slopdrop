import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from t3_parabola_line import *
import time
mp.mp.dps=30
f=mp.mpf
P=[(f('0.7'),f(1),f('0.4')),(f('0.7'),f('0.3'),f('0.4')),(f(0),f(0),f(0)),(f('0.5'),f('1.6'),f('-0.3'))]
FP=[(Fr(7,10),Fr(1),Fr(2,5)),(Fr(7,10),Fr(3,10),Fr(2,5)),(Fr(0),)*3,(Fr(1,2),Fr(8,5),Fr(-3,10))]
for n,k,kap in ((0,1,0),(0,2,0),(1,1,0),(0,1,1),(1,0,2),(0,1,2)):
    t0=time.time()
    for C1 in (2,3):
        g=G(n,k,kap,P,C1=C1); 
        print((n,k,kap),"C1",C1,"G:",[mp.nstr(v.real,14) for v in g],"im",mp.nstr(max(abs(v.imag) for v in g),2))
    p=[mp.mpf(q.numerator)/q.denominator for q in (poly(n,k,kap,*a) for a in FP)]
    print("   poly:",[mp.nstr(v,14) for v in p],"  G-poly:",[mp.nstr(a.real-b,6) for a,b in zip(g,p)],"%.0fs"%(time.time()-t0),flush=True)
