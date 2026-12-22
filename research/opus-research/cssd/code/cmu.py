import subprocess, numpy as np
from fractions import Fraction as Fr
from poly import facets, lattice_points
import os
BIN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'mu')
def prep(pts, F=None, intp=None):
    if F is None: F,verts=facets(pts)
    if intp is None: _,intp=lattice_points(pts,F)
    assert intp
    p=np.array(intp[0]); d=len(p)
    U=np.array([f[0] for f in F]); B=U@p+np.array([f[1] for f in F])
    P=np.array(pts)-p
    s=f"{d} {len(F)}\n"+"".join(" ".join(map(str,list(U[i])+[B[i]]))+"\n" for i in range(len(F)))
    s+=" ".join(f"{P[:,j].min()} {P[:,j].max()}" for j in range(d))+"\n"
    return s
def mu_batch(list_of_inputs):
    out=subprocess.run([BIN],input="".join(list_of_inputs),capture_output=True,text=True,check=True).stdout.split("\n")
    res=[]
    for line in out:
        if line.strip():
            a,b,c=line.split(); res.append(Fr(int(a),int(b)))
    return res
def mu_c(pts): return mu_batch([prep(pts)])[0]
if __name__=="__main__":
    tests=[([(-1,-1),(1,0),(0,1)],1),([(-1,0),(1,0),(0,0),(0,4)],Fr(3,4)),([(1,0,0),(0,1,0),(-1,-1,0),(0,0,4)],Fr(5,4)),
           ([(0,0),(3,0),(0,3),(3,3)],Fr(1,3)),([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1)],Fr(3,2)),
           ([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(-2,-1,-1,-1)],2),([(-1,0,0),(1,0,0),(0,-1,0),(0,1,0),(0,0,-1),(0,0,1)],Fr(3,2))]
    for pts,exp in tests: print(mu_c(pts),exp)
