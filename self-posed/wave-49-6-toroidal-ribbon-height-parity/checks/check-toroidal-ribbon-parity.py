from functools import lru_cache
from itertools import product

def positions(tile,W,H):
    (x,y),steps = tile
    P=[(x%W,y%H)]
    for s in steps:
        x+=1-s; y+=s; P.append((x%W,y%H))
    return P

def check(tiles,W,H,k):
    allp=[q for tile in tiles for q in positions(tile,W,H)]
    assert len(set(allp))==len(allp)==W*H
    assert all(len(s)==k-1 for _,s in tiles)
    return sum(sum(s) for _,s in tiles)%2

def stretch_x(tiles,W,H,k):
    result=[]; occupied=set()
    for (x,y),steps in tiles:
        new_steps=list(steps); crossings=[]; u,v=x,y
        for j,s in enumerate(steps):
            if s: v=(v+1)%H
            else:
                if u==W-1: crossings.append((j,v))
                u=(u+1)%W
        for j,r in reversed(crossings):
            assert r not in occupied; occupied.add(r)
            new_steps[j:j]=[0]*k
        P=positions(((x,y),new_steps),W+k,H)
        for j in range(len(P)//k):
            result.append((P[j*k],tuple(new_steps[j*k:j*k+k-1])))
    result.extend(((W,y),(0,)*(k-1)) for y in range(H) if y not in occupied)
    return result

def transpose(tiles):
    return [((y,x),tuple(1-b for b in s)) for (x,y),s in tiles]

def exhaustive(W,H,k):
    t=set()
    for x,y,s in product(range(W),range(H),product((0,1),repeat=k-1)):
        P=positions(((x,y),s),W,H)
        if len(set(P))!=k: continue
        t.add((sum(1<<(b*W+a) for a,b in P),sum(s)%2))
    inc=[[] for _ in range(W*H)]
    for mask,p in t:
        for i in range(W*H):
            if (mask>>i)&1: inc[i].append((mask,p))
    @lru_cache(None)
    def f(left):
        if not left: return 1
        choices=None
        for i in range(W*H):
            if not (left>>i)&1: continue
            c=[(mask,p) for mask,p in inc[i] if left&mask==mask]
            if choices is None or len(c)<len(choices): choices=c
            if len(choices)<=1:break
        out=0
        for mask,p in choices:
            item=f(left^mask)
            out|=item if p==0 else ((item&1)<<1)|((item&2)>>1)
            if out==3:break
        return out
    return f((1<<(W*H))-1)

n=0
for k in (3,5,7,9,11,15):
    base=[((x,(-x)%k),(1,)+(0,)*(k-2)) for x in range(k)]
    T=base
    for a in range(1,6):
        w=a*k; U=T
        assert check(T,w,k,k)==1
        for b in range(1,6):
            h=b*k
            assert check(U,w,h,k)==1
            U=transpose(stretch_x(transpose(U),h,w,k)); n+=1
        T=stretch_x(T,w,k,k)
e=0
for k in (3,5):
    for W in range(2,7):
        for H in range(W,11):
            if W*H%k or W*H>42:continue
            expected=3 if not (W%k or H%k) else 1
            assert exhaustive(W,H,k)==expected,(W,H,k)
            e+=1
print(f'{n} expanded odd-torus tilings and {e} exact small-torus parity enumerations verified.')

from math import gcd,lcm
def odd_torus(W,H,k):
   w=W-(W%2==0)*k; h=H-(H%2==0)*k
   d=gcd(k,W,H); r=k//d; u=d-1
   assert d>1 and lcm(w//gcd(w,u),h)%r==0
   # The final step is east, so the one north step survives truncation.
   seq=((1,)+(0,)*(d-1))*r
   left={(x,y) for x in range(w) for y in range(h) if (x+y)%d==0}
   T=[]
   while left:
       x,y=min(left)
       cycle=[]
       i,j=x,y
       while (i,j) not in cycle:
           cycle.append((i,j));i=(i+u)%w;j=(j+1)%h
       assert (i,j)==(x,y) and len(cycle)%r==0
       T.extend((c,seq[:-1]) for c in cycle[::r])
       left.difference_update(cycle)
   assert check(T,w,h,k)==1
   if w!=W:T=stretch_x(T,w,h,k)
   if h!=H:T=transpose(stretch_x(transpose(T),h,W,k))
   assert check(T,W,H,k)==1
t=0
for p,a in [(3,2),(3,3),(3,4),(5,2),(7,2)]:
    k=p**a
    for m in range(k,k+8*p,p):
        for h in range(k,k+8*p,p):
            if m*h%k: continue
            odd_torus(m,h,k);t+=1
print(f'{t} prime-power tori verified, including partially shared divisors and multiple seam crossings.')
