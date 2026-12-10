"""Exact maximal modular cuts and cubic corrections on small illustrative matroids."""
from itertools import combinations
from verify_cubic_mixed_beta import ranks, calculate_from_ranks
from search_negative_cubic_mixed import connected

def submask_insert(s,i,value):
    a=1<<i
    return (s&(a-1))|((s&~(a-1))<<1)|(a if value else 0)

def marks(M, i):
    return ([M[submask_insert(s,i,False)] for s in range(len(M)//2)],
            [M[submask_insert(s,i,True)]-1 for s in range(len(M)//2)])

def dual(M):
    E=len(M)-1
    return [s.bit_count()+M[s^E]-M[E] for s in range(E+1)]

def maximal_count(M):
    ok=0
    for i in range((len(M)-1).bit_count()):
        N,K=marks(M,i)
        E=len(N)-1
        flats=[F for F in range(E+1)
               if all((F>>j)&1 or N[F|1<<j]>N[F] for j in range(E.bit_count()))]
        cut={F for F in flats if N[F]>K[F]}
        supers={F:{G for G in flats if (G&F)==F} for F in flats}
        def possible(G):
            work=cut|supers[G]
            while 0 not in work:
                q=set()
                for F,H in combinations(work,2):
                    if N[F]+N[H]==N[F|H]+N[F&H]:
                        q.update(supers[F&H]-work)
                if not q:return True
                work.update(q)
            return False
        ok+=not any(possible(F) for F in flats if F not in cut)
    return ok

def vals(M):
    out=[]
    for i in range((len(M)-1).bit_count()):
        N,K=marks(M,i)
        if connected(N) and connected(K):
            out.append(calculate_from_ranks(N,K))
    return out

if __name__=='__main__':
    pairs=[3,12,48,192]
    bad={pairs[i]|pairs[j] for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3)]}
    V=[min(s.bit_count(),4)-int(s in bad) for s in range(256)]
    line={sum(1<<(j-1) for j in range(1,8) if (j&x).bit_count()%2==0) for x in range(1,8)}
    F=[min(s.bit_count(),3)-int(s in line) for s in range(128)]
    for name,M in [('Fano',F),('Vamos',V)]:
        result=vals(M)
        print(name,'maximal primal and dual:',maximal_count(M),maximal_count(dual(M)),
              'cubic corrections:',result,flush=True)
