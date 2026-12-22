# exact: bond-reflected graph H: vertices 0,1,3,4 and a clique h_1..h_k (each bonded h_i - theta h_i);
# edges 3-0,3-1,4-0, h_i-0, h_i-1. x=1,y=4. exact integer counts f(x,y), f(x,theta y).
import sys
from functools import lru_cache
sys.setrecursionlimit(10**6)
E=[(3,0),(3,1),(4,0)]; ix={0:0,1:1,3:2,4:3}
nb=[0]*8
for a,b in E:
    a,b=ix[a],ix[b]
    for s in(0,4): nb[a+s]|=1<<(b+s); nb[b+s]|=1<<(a+s)
hubadj=[0,1,4,5]; HL=0b0011; HR=0b00110000
def Z(S,k):
    # state: mask on 8 ordinary vertices, (n hub pairs empty, l left only, r right only); forward DP by total count
    cur={(0,k,0,0):1}
    for step in range(8+2*k):
        new={}
        for (m,e,l,r),w in cur.items():
            b=k-e-l-r; hl=l+b>0; hr=r+b>0
            for v in range(8):
                if m>>v&1: continue
                ok=(S>>v&1) or (nb[v]&m) or (v in(0,1) and hl) or (v in(4,5) and hr)
                if ok:
                    t=(m|1<<v,e,l,r); new[t]=new.get(t,0)+w
            # hub additions
            L=hl or (m&HL); R=hr or (m&HR)
            def add(t,c):
                if c: new[t]=new.get(t,0)+w*c
            if L: add((m,e-1,l+1,r),e)
            if R: add((m,e-1,l,r+1),e)
            add((m,e,l,r-1),r)   # left twin of a right-only pair: bonded, always available
            add((m,e,l-1,r),l)
        cur=new
    return cur.get((255,0,0,0),0)
x,y,ty=1,3,7
for k in map(int,sys.argv[1:]):
    g1,g4=Z(1<<x,k),Z(1<<y,k)
    a=Z(1<<x|1<<y,k)-g1-g4; b=Z(1<<x|1<<ty,k)-g1-g4
    print(k,a,b,a/b,flush=True)
