"""Compare the proposed exact classification with all closed bicliques for n<=7."""
from itertools import combinations
from math import comb

def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1

def subsets(mask):
    s=mask
    while True:
        yield s
        if not s:
            break
        s=(s-1)&mask

def blocks(mask,k):
    if k==0:
        yield (),mask
    elif mask.bit_count()>=k:
        i=mask & -mask
        for seq,rem in blocks(mask-i,k):
            yield seq,rem+i
        for j in bits(mask-i):
            for seq,rem in blocks(mask-i-j,k-1):
                yield seq+(i+j,),rem
        for seq,rem in blocks(mask-i,k-1):
            yield seq+(i,),rem

def family(members):
    return sum(1<<j for j in set(members))

def expected(n,t):
    ground=(1<<n)-1
    if n<=2*t-1:
        A=1<<ground
        B=family(i for i in range(1<<n) if i.bit_count()==t)
        return {(A,B),(B,A)}
    result=set()
    for k in ([0] if t==0 else [2*t-1,2*t]):
        for seq,rem in blocks(ground,k):
            assert len(seq)==k
            layer=[sum(s) for s in combinations(seq,t)]
            trans=[0]
            for block in seq:
                trans=[s+x for s in trans for x in bits(block)]
            for X in subsets(rem):
                A=family(s+x for s in layer for x in subsets(X))
                B=family(s+y for s in trans for y in subsets(rem-X))
                result.update(((A,B),(B,A)))
    return result

def actual(n,t):
    N=1<<n
    eligible=family(i for i in range(N) if i.bit_count()>=t)
    neighbors={i:family(j for j in range(N) if ((i.bit_length()-1)&j).bit_count()==t)
               for i in bits(eligible)}
    target=comb(n,t) if n<2*t else comb(2*t,t)<<(n-2*t)
    result=set()
    def close(B):
        A=eligible
        for b in bits(B):
            A &= neighbors[b]
        return A
    def visit(A,B,remaining):
        product=A.bit_count()*B.bit_count()
        assert product<=target
        if product==target:
            result.add((A,B))
        if (A|remaining).bit_count()*B.bit_count()<=target:
            return
        while remaining:
            i=remaining & -remaining
            remaining-=i
            if (A|remaining|i).bit_count()*B.bit_count()<target:
                break
            if A&i:
                continue
            new_B=B&neighbors[i]
            if new_B.bit_count()*(A|remaining|i).bit_count()<target:
                continue
            new_A=close(new_B)
            if new_A&~(A|remaining|i):
                continue
            visit(new_A,new_B,remaining)
    visit(close(eligible),eligible,eligible)
    return result

if __name__=="__main__":
    for n in range(8):
        counts=[]
        for t in range(n+1):
            predicted=expected(n,t)
            observed=actual(n,t)
            assert predicted==observed, (n,t,len(predicted),len(observed))
            counts.append(len(observed))
        print(n,counts)
