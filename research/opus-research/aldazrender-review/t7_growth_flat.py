"""Growth of the double-contour solution for data t^kap on the parabolic cylinder (kap=2,4,6,8), against the polynomial one."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from t3_parabola_line import *
f=mp.mpf; P=[(f(0),f(0),f(1)),(f('.5'),f(1),f(1)),(f('.5'),f('1.4'),f('.5'))]; FP=[(Fr(0),Fr(0),Fr(1)),(Fr(1,2),Fr(1),Fr(1)),(Fr(1,2),Fr(7,5),Fr(1,2))]
for kap in (2,4,6,8):
    mp.mp.dps=20+2*kap; g=G(0,0,kap,P,C1=1.5,deg=16,nz=int(4*(kap+2)))
    p=[float(poly(0,0,kap,*q)) for q in FP]
    print("kap=%d G ="%kap,[mp.nstr(v.real,8) for v in g],"poly =",["%.6g"%v for v in p]," max|G|^(1/N)=%.3f poly %.3f"%(float(max(abs(v) for v in g))**(1/kap),max(map(abs,p))**(1/kap)),"trace err",mp.nstr(abs(g[1]-1),2),flush=True)
