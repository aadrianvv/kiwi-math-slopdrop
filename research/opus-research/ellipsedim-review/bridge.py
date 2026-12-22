"""The bridge poset -> convex geometry of the note's Section 3, checked on small grids:
four orders (coordinate i first, ties by the other coordinates) realize the product order on [m]^4;
the geometry they generate has singleton closures = down-sets, and convex dimension 4.
Also with the three-dimensional standard example S_3 placed below the grid."""
from itertools import product
from cdim import generated, cdim
def check(name,elts,leq,orders):
    n=len(elts); rk=[{e:i for i,e in enumerate(o)} for o in orders]
    real=all(leq(x,y)==all(r[x]<=r[y] for r in rk) for x in elts for y in elts)
    ix={e:i for i,e in enumerate(elts)}
    F=generated([[ix[e] for e in o] for o in orders],n)
    down=True
    for x in elts:
        c=(1<<n)-1
        for f in F:
            if f>>ix[x]&1: c&=f
        down&= c==sum(1<<ix[y] for y in elts if leq(y,x))
    acc=all(f==(1<<n)-1 or any(not f>>x&1 and (f|1<<x) in F for x in range(n)) for f in F)
    print(name,": points",n,"realizer",real,"singleton closures are down-sets",down,
          "closed sets",len(F),"extension property",acc,"convex dimension",cdim(sorted(F),n))
G=list(product(range(2),repeat=4)); le=lambda x,y:all(a<=b for a,b in zip(x,y))
GO=[sorted(G,key=lambda x:(x[i],)+x[:i]+x[i+1:]) for i in range(4)]
check("[2]^4",G,le,GO)
A=['a0','a1','a2'];B=['b0','b1','b2']; X=A+B+G
def leq(x,y):
    s=isinstance(x,str); t=isinstance(y,str)
    if s and t: return x==y or (x[0]=='a' and y[0]=='b' and x[1]!=y[1])
    if s!=t: return s
    return le(x,y)
def so(i):
    j,k=[t for t in range(3) if t!=i]
    return [A[j],A[k],B[i],A[i],B[j],B[k]]
check("S_3 below [2]^4",X,leq,[so(min(i,2))+GO[i] for i in range(4)])
