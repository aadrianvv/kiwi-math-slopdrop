from functools import lru_cache
from itertools import product, combinations
from math import comb
from verify_speyer_nested_cap_bound import defect, u

@lru_cache(None)
def words(a,b,c):
    if min(a,b,c)<0: return ()
    if a==b==c==0: return ("",)
    return tuple("R"+x for x in words(a-1,b,c)) + tuple("B"+x for x in words(a,b-1,c)) + tuple("D"+x for x in words(a,b,c-1))

def slope(w):
    # Twice the vertical height at integer total positions, starting (0,0).
    a=[0]
    for ch in w:
        y=a[-1]
        if ch=="R": a.append(y+2)
        elif ch=="B": a.append(y)
        else: a.extend((y+1,y+2))
    return a

def ferroni(w,r,Z):
    # Upper prefix counts of a Schubert comparison with cyclic-flat chain Z.
    x=y=1
    for ch in w:
        p=x+y
        v=min([r,p]+[k+max(0,p-h) for h,k in Z])
        if y>v or (ch!="B" and y>=v): return False
        x+=(ch!="R")
        y+=(ch!="B")
    return True

def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

def ratio_numerators(r,c,k,b,i):
    # Returns exact cap coefficient, restricting the displayed binomial ratios to feasible terms.
    from fractions import Fraction
    h=k+b; n=r+c
    ans=0
    for wall in (False,True):
        for j in range(1 if wall else 0,b+(1 if wall else 0)):
            for z in range(1 if wall else 0,j+1):
                d=h-z-(not wall)
                A=d-j; T=j-z
                den=choose(n-i-1,d)
                if den==0: continue
                q=Fraction(choose(i-1,z)*choose(r-i,A)*choose(c-i,T),den)
                ans+=q*(Fraction(z,d) if wall and d else (0 if wall else 1))
    v=ans*u(r,r+c,i)
    assert int(v)==v
    return int(v)

if __name__=="__main__":
    pairs=chains=0
    for r,c in product(range(2,7),repeat=2):
        n=r+c
        Z=[(k+b,k) for k in range(1,r) for b in range(1,c)]
        for i in range(1,min(r,c)+1):
            W=words(r-i,c-i,i-1); assert len(W)==u(r,n,i)
            scans=[slope(w) for w in W]
            for h,k in Z:
                b=h-k
                shown=sum(ys[h-1]>2*(k-1) for ys in scans)
                assert shown == defect(r,c,k,b)[i] == ratio_numerators(r,c,k,b,i), (r,c,k,b,i,shown)
                assert all(ferroni(w,r,[(h,k)]) == (ys[h-1]<=2*(k-1)) for w,ys in zip(W,scans))
                pairs+=1
            for (h,k),(H,K) in combinations(Z,2):
                if not (k<K and h-k<H-K): continue
                assert all(ferroni(w,r,[(h,k),(H,K)]) == (ys[h-1]<=2*(k-1) and ys[H-1]<=2*(K-1))
                           for w,ys in zip(W,scans))
                chains+=1
    print(f"Checked {pairs} singleton and {chains} two-cut coefficient settings.")
