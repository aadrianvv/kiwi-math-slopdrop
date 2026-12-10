from itertools import combinations
def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
        if a&8:a^=11
    return v
V=[(1,a,b) for a in range(8)for b in range(8)]+[(0,1,a)for a in range(8)]+[(0,0,1)]
V=[v for v in V if v not in ((1,1,1),(1,0,1),(1,1,0))]
assert len(V)==70
def dot(x,y):return mul(x[0],y[0])^mul(x[1],y[1])^mul(x[2],y[2])
N=[{j for j,y in enumerate(V) if j!=i and dot(x,y)==0} for i,x in enumerate(V)]
assert sum(map(len,N))==602
assert all(len(N[i]&N[j])<=1 for i,j in combinations(range(70),2))
print('70 vertices, 301 edges, every pair has at most one common neighbor')
