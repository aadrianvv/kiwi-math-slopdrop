"""Exact consistency checks for the binary square example. Requires SymPy."""
from itertools import product
from sympy import Matrix, zeros

def check():
    clusters = [[2*i, 2*i+1] for i in range(6)]
    nodes = range(12)
    edges = [list(product(clusters[i], clusters[(i+1)%6])) for i in range(6)]
    opp = [e for i in range(3) for e in product(clusters[i], clusters[i+3])]
    R = Matrix([[int(v in e) for v in nodes] for group in edges for e in group])
    A = [Matrix([int(i == 2*s) for i in range(6) for _ in edges[i]]) for s in range(3)]
    X = [Matrix([int((i-2*t)%6 in (2,3,4)) for i in range(6) for _ in edges[i]]) for t in range(3)]
    Y = [zeros(12,1), Matrix([int(v in clusters[0])-int(v in clusters[3]) for v in nodes]),
         Matrix([int(v in clusters[1])-int(v in clusters[4]) for v in nodes])]
    assert R.rank() == 11
    V, F, H, coords = [], [], [], []
    for t in range(3):
        for v in [None, *nodes]:
            y = Y[t] + Matrix([int(u==v) for u in nodes])
            x = X[0] + R*y
            assert x == X[t] + (R[:,v] if v is not None else zeros(24,1))
            for s,i in [((t+1)%3,(2*t+4)%6), ((t+2)%3,(2*t+3)%6)]:
                assert x == A[s] + sum((R[:,u] for u in clusters[i]+[v] if u is not None),zeros(24,1))
            b = [y[u]+y[w] for u,w in opp] + [1-sum(y)]
            assert set(b) <= {0,1}
            V.append(x)
            F.append(Matrix(list(x)+b))
            for bits in product([0,1],repeat=3):
                a,bb,c=bits
                if (1-a+c,2-bb-c) != (x[0]+y[1]+y[7],x[8]+y[5]+y[11]):
                    continue
                H.append(Matrix(list(x)+b+list(bits)+[1-e for e in bits]))
                coords.append(Matrix(b[:12]+list(bits)))
    S = Matrix.hstack(*V)
    assert S.shape == (24,39) and S.rank()==12
    B = Matrix.hstack(*coords)
    assert (B-B[:,0]*Matrix.ones(1,B.cols)).rank()==12
    assert len({tuple(b) for b in coords}) == len(H)
    for cols,dim in [(F,11),(H,12)]:
        M = Matrix.hstack(*cols)
        assert M.rank()==dim+1
        tight = [tuple(j for j in range(M.cols) if M[i,j]==0) for i in range(M.rows)]
        assert len(set(tight))==M.rows
        for js in tight:
            assert M[:,list(js)].rank()==dim
        print(f"Dimension {dim}, facets {M.rows}, vertices {M.cols}, retained rank {S.rank()}")
    total = sum(2**int(sum(col[24:,:])) for col in H)
    print(f"Wedge facets {43+19}, vertices {total}, binary coordinates 34 before restricting to 31")

if __name__ == "__main__":
    check()
