"""Small exact resolving-set enumeration and independent 13-point equality check."""
import itertools,random
def colvec(support,m):
    return sum(1<<(2*i) for i in support)

def separates(columns,k):
    s=set()
    for I in itertools.combinations(columns,k):
        v=sum(I)
        if v in s:return False
        s.add(v)
    return True

def minimum(n):
    rows=list(itertools.combinations(range(n),3))
    pairs=list(itertools.combinations(rows,2));p=(1<<len(pairs))-1
    covers=[sum(1<<j for j,(A,B) in enumerate(pairs) if len(set(T)&set(A))!=len(set(T)&set(B))) for T in rows]
    for k in range(len(rows)+1):
        for I in itertools.combinations(range(len(rows)),k):
            acc=0
            for i in I:acc|=covers[i]
            if acc==p:return k

def known_shape_13():
    # The published type inventory (6 leaves, 3 dual edges, 4 weight-3 columns).
    # Find witnesses without relying on or transcribing any illustration.
    fixed=[(j,) for j in range(6)]+[(0,1,2),(3,4,5),(6,7)]
    seen=set()
    for a,b,c,d,e,f in itertools.permutations(range(6)):
        for variable in ([(a,b),(c,6),(d,e,7),(f,6,7)],[(a,6),(b,7),(c,d,6),(e,f,7)]):
            supports=tuple(sorted(map(tuple,map(sorted,fixed+variable))))
            if supports in seen:continue
            seen.add(supports)
            assert all(sum(i in s for s in supports)==3 for i in range(8))
            X=[colvec(s,8) for s in supports]
            if separates(X,3):
                assert separates(X,1) and separates(X,2)
                return supports,len(seen)
    return None,len(seen)
if __name__=='__main__':
    for n in range(5,8):
        v=minimum(n)
        assert 13*v>=8*(n-1)
        print('Exhaustive ground size',n,'minimum',v,flush=True)
    # Independent annealing witness from Screens/johnson_13_minimum_screen.cpp.
    W=["5","036","012","7","257","2","4","3","","07","134","456","16"]
    supports=[tuple(map(int,x)) for x in W]
    assert all(sum(i in x for x in supports)==3 for i in range(8))
    X=[colvec(x,8) for x in supports]
    for k in (1,2,3):assert separates(X,k)
    print('Independent 13-point/8-landmark resolving block, verified 286 triple sums:',W)
    # Exhaustive integer charge for support counts in A,U and outside.
    for j in range(3,51):
        for a in range(j+1):
            for u in range(j-a+1):
                q=5*a+2*u
                assert q<=12*(j-2)+3*(j==a==3)
    print('Integer weights verified for all incidence profiles of sizes 3 through 50.')
