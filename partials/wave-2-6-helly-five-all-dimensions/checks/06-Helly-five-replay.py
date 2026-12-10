"""Exact construction check using integer exposures and a box certificate."""
from itertools import combinations, product
N=5
def tri(i,j,k):
    return tuple((a==i)+(a==j)-(a==k) for a in range(N))
def weight(x, w):
    return sum(a*b for a,b in zip(x,w))
G={tri(i,j,k) for k in range(N) for i,j in combinations(range(N),2) if k not in (i,j)}
W={tuple(-1 if a in pair else 1 for a in range(N)) for pair in [(0,1),(2,3)]}
Y={tuple(2*(a==(k+1)%N)-(a==k) for a in range(N)) for k in range(N)}
V=G|W|Y
assert len(V)==37
for v in V:
    if v in Y:
        j=v.index(2); w=[int(a==j) for a in range(N)]
    elif v in W:
        w=[-int(z==-1) for z in v]
    else:
        k=v.index(-1); i,j=[a for a,z in enumerate(v) if z==1]
        # Lexicographic objectives: first x_k minimum, then x_i+x_j max,
        # then suppress the extra positive coordinate of the unique W,
        # and distinguish the remaining Y by x_i−x_j.
        w=[0]*N; w[k]=-10000; w[i]=100; w[j]=100
        ws=[u for u in W if u[k]==-1 and u[i]+u[j]==2]
        if ws:
            l=next(a for a in range(N) if a not in (i,j,k) and ws[0][a]==1)
            w[l]=-10
        ys=[u for u in Y if u[k]==-1 and u[i]+u[j]==2]
        if ys:
            w[ys[0].index(2)]-=1
    assert all(weight(v,w)>weight(u,w) for u in V-{v}), (v,w)
E={tuple(int(a==i) for a in range(N)) for i in range(N)}
for e in E:
    assert any(all(a+b==2*c for a,b,c in zip(x,y,e)) for x,y in combinations(V,2))
for z in product(range(-1,3), repeat=N):
    if sum(z)!=1 or z in V|E: continue
    if 2 in z:
        j=z.index(2)
        assert len([v for v in V if v[j]==2])==1
    else:
        assert sum(a==-1 for a in z)==2
        assert all(any(v[j]>-1 for j in range(N) if z[j]==-1) for v in V)
print("37 strictly exposed integer vertices; exactly five nonvertex lattice points.")
