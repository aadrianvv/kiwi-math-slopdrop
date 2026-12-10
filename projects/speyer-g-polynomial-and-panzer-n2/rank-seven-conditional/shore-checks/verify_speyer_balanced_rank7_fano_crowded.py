"""Exact four normal forms for the crowded balanced rank-seven binary case."""
from verify_cubic_mixed_beta import ranks
from search_negative_cubic_mixed import gf2_ranks, connected
from verify_speyer_positive_envelope import exact
from verify_speyer_ballot_divided_symmetrization import one

def rankrows(A,m):
    return gf2_ranks(A)[-1]

def construction(j):
    F=list(range(1,8))
    # A row of D annihilates each of the three rows of F.
    ker=[u for u in range(1,128) if all(
        sum(bool(u>>i&1) and bool(F[i]>>k&1) for i in range(7))%2==0 for k in range(3))]
    R=[]
    for a in ker:
        if rankrows(R+[a],7)>len(R):R.append(a)
    assert len(R)==4
    D=[sum(1<<k for k,u in enumerate(R) if u>>i&1) for i in range(7)]
    X=[F[i] if F[i] in tuple(1<<k for k in range(j)) else 0 for i in range(7)]
    return F+[x+(d<<3) for x,d in zip(X,D)]

def cyclic_flats(R):
    E=len(R)-1; n=E.bit_count()
    F=[]
    for S in range(1,E):
        s=R[S]
        if all(R[S^(1<<i)]==s if S>>i&1 else R[S|(1<<i)]>s for i in range(n)):
            F.append((S,s))
    return sorted(F,key=lambda a:a[0].bit_count())

if __name__=="__main__":
    outputs=[]
    for j in range(4):
        C=construction(j); R=gf2_ranks(C); E=len(R)-1
        assert R[-1]==7 and R[127]==3 and R[E^127]==4+j
        Z=tuple(cyclic_flats(R))
        g=[exact(7,14,Z,i) for i in range(1,8)]
        # The word evaluator carries the global component sign.
        assert g==[one(7,14,Z,i) for i in range(1,8)]
        if j==0:
            assert not connected(R)
            g=[-x for x in g]
        else:
            assert connected(R)
        assert min(g)>=0
        print(j,C,g,'connected',connected(R),flush=True)
        outputs.append(g)
    assert outputs==[[0,9,30,43,30,9,0],[9,30,43,30,9,0,0],[18,78,128,92,25,0,0],[24,112,190,137,36,0,0]]
