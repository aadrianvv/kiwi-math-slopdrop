"""Finite rank-size table for boundary.md. Standard library only, exact arithmetic."""
from fractions import Fraction as Q
from math import comb, isqrt

def end(p,q):
    # Squared norm upper bound on the two transitions 1,p,q.
    return min(4*q, q+3*comb(p,2))

def middle(p,q):
    # Squared norm upper bound on one internal transition.
    p,q=sorted((p,q))
    if p==2:
        rad=(q-1)**2+4
        up=Q(1+isqrt(10**12*rad),10**6)
        return (q+1+up)/2
    if p==q==3:return 4
    return p+q-1

def survives(value,steps,exponent):
    # Test value / (2**steps * y**exponent) > (811/1000)**2.
    return Q(value,2**steps)**5 > Q(811,1000)**10 * Q(9,2)**exponent

def extend(profile,value,exponent):
    # The final singleton and preceding rank are still to be appended.
    k=len(profile)
    if not survives(value,k,exponent):return
    q=profile[-1]
    for p in (2,3,4):
        word=profile+(p,)
        L=k+2
        S=1+sum(word)
        D=7*L-3*S
        final=value*end(p,q)
        assert exponent+2*p+q-5==2*S-3*L
        if (D<0 or D in (1,2,3,4)) and word<=word[::-1] and survives(final,L,2*S-3*L):
            yield D,''.join(map(str,word)),isqrt(int(final))
    for p in (2,3,4):
        yield from extend(profile+(p,),value*middle(q,p),exponent+q+p-3)

def table():
    for p in (2,3,4):
        for q in (2,3,4):
            yield from extend((p,q),end(p,q),2*p+q-5)

if __name__=='__main__':
    targets={1:(4,9,8),2:(5,11,14),3:(6,13,22),4:(1,1,1)}
    for d,word,c in sorted(table()):
        print(d,word,c)
        if word=='222233':c=36   # separate two-by-three argument
        if word=='22233':c=22
        if word=='333':c=11
        n,s,h=targets[d%5]
        length=1+len(word)
        cost=1+sum(map(int,word))
        assert Q(c,h)**10 <= Q(2)**(5*(length-n))*Q(9,2)**(2*(cost-s)-3*(length-n))
