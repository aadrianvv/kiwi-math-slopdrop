"""Exact cubic deletion-contraction degree from graphic subset ranks."""
from functools import lru_cache

def ranks(v, edges):
    n=len(edges); out=[]
    for mask in range(1<<n):
        par=list(range(v))
        def find(a):
            while par[a]!=a:a=par[a]
            return a
        rank=0
        for i,(a,b) in enumerate(edges):
            if (mask>>i)&1:
                a,b=find(a),find(b)
                if a!=b:par[a]=b;rank+=1
        out.append(rank)
    return out

def calculate(v, edges, e, return_data=False):
    E=(1<<len(edges))-1
    N=ranks(v,edges); ext=ranks(v,edges+[e])
    K=[ext[S|(E+1)]-1 for S in range(E+1)]
    return calculate_from_ranks(N,K,return_data)

def calculate_from_ranks(N,K,return_data=False):
    E=len(N)-1
    n=E.bit_count()
    delta=[a-b for a,b in zip(N,K)]
    flats=[F for F in range(E+1) if all((F>>i)&1 or K[F|1<<i]>K[F] for i in range(n))]
    @lru_cache(None)
    def beta(A,B):
        k=K[B]-K[A]
        if k==0:return 0
        S=T=B^A; value=0
        while True:
            value+=(-1)**S.bit_count()*(k+K[A]-K[S|A])
            if not S:break
            S=(S-1)&T
        return (-1)**(k-1)*value
    @lru_cache(None)
    def mixed(A,B):
        assert delta[B]-delta[A]==1
        a=(B^A)&-(B^A)
        ans=beta(A,B)
        for H in flats:
            if H!=A and H!=B and H&A==A and H&B==H:
                ans+=beta(A,H)*beta(H,B)*(delta[H]-delta[A]-bool(H&a))
        assert ans>=0,(A,B,ans)
        return ans
    lambdas={}
    for F in flats[1:-1]:
        lambdas[F]=mixed(0,F)*beta(F,E) if delta[F] else beta(0,F)*mixed(F,E)
    b=sum(w for F,w in lambdas.items() if F&1)
    assert all(sum(w for F,w in lambdas.items() if F>>i&1)==b for i in range(n))
    degree=sum(w*N[F] for F,w in lambdas.items())-(N[E]+1)*b
    return (degree,b,lambdas,N,K,delta) if return_data else degree

if __name__=='__main__':
    for q in range(3,8):
        es=[(a,b) for a in range(2) for b in range(2,2+q)]
        degree,b,lambdas,N,K,delta=calculate(q+2,es,(2,3),True)
        assert degree==1
        if q>=4:
            E=(1<<len(es))-1
            paths=[{2,3}]+[{i} for i in range(4,q+2)]
            cover=[E^sum(1<<j for j,(_,b) in enumerate(es) if b in P) for P in paths]
            assert [lambdas[F] for F in cover]==[1]+[2]*(q-2)
            assert all(sum((F>>i)&1 for F in cover)==q-2 for i in range(len(es)))
            assert sum(N[F] for F in cover)<(q-2)*(N[E]+1)
        print('K_2,%d with cross-link:'%q, 'cubic correction',degree, 'curve degree',b,
              'live flats',sum(w>0 for w in lambdas.values()))
    for p,q in ((3,4),(3,5),(3,6)):
        es=[(a,b) for a in range(p) for b in range(p,p+q)]
        degree,b,lambdas,*_=calculate(p+q,es,(0,1),True)
        print('K_%d,%d with same-side link:'%(p,q),'cubic correction',degree,'curve degree',b)
