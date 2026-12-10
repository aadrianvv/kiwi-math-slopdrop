"""Exact checks for the shared-parameter fixture and the dyadic band bound."""
from collections import Counter

def G(S):
    return Counter(2*x-3*y for x in S for y in S)

def R(g,n):
    return sum(c*g[n-t] for t,c in g.items())

menus={1:[0,4],3:[0,6],5:[0,2],9:[0],16:[0,15],22:[0,12,15],25:[0,6,18]}
old=G(menus)
new=G([x+t*1000 for x,T in menus.items() for t in T])
assert [R(old,n) for n in (58,64)] == [20,20]
assert [R(new,n) for n in (58,64)] == [20,44]
assert all(c%2==0 for t,c in new.items() if t>0 and new[64-t])
for m in range(1,11):
    P=[2**i-1 for i in range(m+1)]
    Q=[0]+[2**i for i in range(m+1)]
    F=Counter(i+j for i in P for j in Q)
    both=Counter()
    for i,fi in F.items():
        for j,fj in F.items(): both[i+j]+=fi*fj
    assert max(both.values()) <= 48
    if m>=5: assert both[40] == 48
print('Shared fixture and ten dyadic truncations passed.')
oldE={1,8,9,20,30,32}
menus={1:[0,2],8:[0,2],9:[0,2,3,6],20:[0],30:[0,3,6],32:[0]}
newE={x+t*1000 for x,T in menus.items() for t in T}
assert len(newE-oldE)==7
src=G(oldE)
dst=G(newE)
assert [R(src,n) for n in (2,12,26,28)]==[4,8,8,10]
assert [R(dst,n) for n in (2,12,26,28)]==[4,8,8,40]
assert all(c%2==0 for t,c in dst.items() if t>0 and dst[28-t])
for W,total in [([45,49,87,97,101,103,105,143,185,269],32),
                ([37,57,61,63,93,109,201,205,423,597,633,741],36)]:
    A=G(W)
    assert not A[0] and not any(A[3*w] or A[-2*w] for w in W)
    assert all(c==2 for t,c in A.items() if t>0 and A[-t])
    assert R(A,0)==total
print('Three-target protection and both superseded 32/36 fillers passed.')
