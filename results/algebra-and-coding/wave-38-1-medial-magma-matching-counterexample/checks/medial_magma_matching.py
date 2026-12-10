from itertools import combinations, product
from collections import Counter
import sys
q=int(sys.argv[1]) if len(sys.argv)>1 else 3
assert q in (2,3) # prime fields
P=[x for x in product(range(q),repeat=5) if next((a for a in x if a),0)==1]
index={p:i for i,p in enumerate(P)}
def rref_subspaces():
    for piv in combinations(range(5),3):
        slots=[(i,j) for i in range(3) for j in range(piv[i]+1,5) if j not in piv]
        for vals in product(range(q),repeat=len(slots)):
            mat=[[int(j==piv[i]) for j in range(5)] for i in range(3)]
            for (i,j),v in zip(slots,vals):mat[i][j]=v
            mask=0
            for coefs in product(range(q),repeat=3):
                if next((a for a in coefs if a),0)!=1:continue
                v=tuple(sum(a*r[j] for a,r in zip(coefs,mat))%q for j in range(5))
                d=next(x for x in v if x)
                v=tuple(x*pow(d,-1,q)%q for x in v)
                mask|=1<<index[v]
            yield mask
S=sorted(rref_subspaces())
n=len(S);v=len(P); t0=0
assert len(set(S))==n and set(x.bit_count() for x in S)=={q*q+q+1}
through=Counter()
for x in S:
    while x:
        b=x&-x; x^=b
        through[b.bit_length()-1]+=1
assert set(through.values())==({130} if q==3 else {35})
assert (v,n)==((121,1210) if q==3 else (31,155))
def color(i,j):
    if i<v and j<v:return t0
    z=S[i]&S[j]
    return (z&-z).bit_length()-1
tables=[[0]*v for _ in S]
for i in range(n):
    for j in range(i,n):
        c=color(i,j)
        assert 0<=c<v
        tables[i][c]+=1
        if i!=j:tables[j][c]+=1
assert all(sum(r)==n for r in tables)
assert all(color(i,j)==t0 for i in range(v) for j in range(v))
F=Fx=0
for i in range(n):
    for j in range(i+1,n):
        z=S[i]&S[j]
        assert z.bit_count() in (1,q+1)
        c0=color(i,j)
        assert c0==0 or (z>>c0)&1
        z|=1 # the special output need not be contained in both subspaces
        h=0
        while z:
            p=z&-z;z^=p;c=p.bit_length()-1
            h+=min(tables[i][c],tables[j][c])
        F=max(F,h)
        # The excluded entries x=b, y=a have the same color by commutativity.
        assert tables[i][c0]>0 and tables[j][c0]>0
        Fx=max(Fx,h-1)
print(f'q={q}; elements={n}; output alphabet={v}; unrestricted maximum={F}; source maximum={Fx}')
if q==3:assert F<=602 and Fx<(n-1)//2
