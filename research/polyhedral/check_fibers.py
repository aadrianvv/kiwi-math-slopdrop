"""Exact corank-one examples. Python standard library only."""
from collections import Counter
from itertools import product

def difference(f, shift):
    g=f.copy()
    i,j,k=shift
    for (x,y,n),v in f.items():
        g[x+i,y+j,n+k]-=v
    return Counter({u:v for u,v in g.items() if v})

def certify(a,b,c,d):
    # Project conv(+-a e1, +-b e2, c e3, -d e3) onto the first two axes.
    # Split lattice points into |x|/a and |y|/b residue classes, with
    # positive and negative rays separate and 0 in the positive ray.
    # The series in each class starts at height n0, and its coefficient
    # for n0+k is f0+(c+d)k. Clear (1-t)^2 and the unused ray factors.
    num=Counter()
    for sx,sy,i,j in product((-1,1),(-1,1),range(a),range(b)):
        x=sx*(i+(sx<0))
        y=sy*(j+(sy<0))
        u=abs(x)*b+abs(y)*a
        n0=(u+a*b-1)//(a*b)
        t=n0*a*b-u
        f0=1+c*t//(a*b)+d*t//(a*b)
        part=Counter({(x,y,n0):f0,(x,y,n0+1):c+d-f0})
        part=difference(difference(part,(-sx*a,0,1)),(0,-sy*b,1))
        num.update(part)
    # Opposite corners are exposed so their factors cannot cancel.
    planes={}
    for (x,y,n),v in num.items():
        planes.setdefault((x,y),Counter())[n]+=v
    powers=[]
    for f in planes.values():
        if not any(f.values()):
            continue
        if sum(f.values()):
            powers.append(0)
        elif sum(n*v for n,v in f.items()):
            powers.append(1)
        else:
            powers.append(2)
    s=min(powers)
    reduced=[]
    for f in planes.values():
        for _ in range(s):
            total=0
            for n in range(max(f)+1):
                total+=f[n]
                f[n]=total
            assert total==0
        reduced.extend(f.values())
    assert (min(reduced)>=0)==(s==2)
    return 6-s

if __name__=="__main__":
    counts=Counter(certify(*p) for p in product(range(1,6),repeat=4))
    print("Projected octahedra checked by reduced denominator degree",dict(counts))
