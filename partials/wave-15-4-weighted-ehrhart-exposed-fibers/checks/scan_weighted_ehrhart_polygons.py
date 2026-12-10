from collections import Counter
import random

def cross(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(S):
    S=sorted(set(S))
    def half(S):
        H=[]
        for v in S:
            while len(H)>1 and cross(*H[-2:],v)<=0:H.pop()
            H.append(v)
        return H[:-1]
    return half(S)+half(S[::-1])
def shift_add(R,S,w,c):
    for k,v in S.items():R[k+w]+=v*c
    for k in list(R):
        if not R[k]:del R[k]
def multiply(H,w):
    out=[Counter() for S in range(len(H)+1)]
    for n,S in enumerate(H):
        shift_add(out[n],S,0,1)
        shift_add(out[n+1],S,w,-1)
    return out
def divide(H,w):
    T=[Counter()]
    for S in H:
        r=Counter(S)
        shift_add(r,T[-1],w,1);T.append(r)
    return T[1:-1] if not T[-1] else None
def check(P,u,v):
    ws=[u*a+v*b for a,b in P]
    factors=list(set(ws))+list(set(a for a,b in zip(ws,ws[1:]+ws[:1]) if a==b))
    D=len(factors)
    H=[]
    for n in range(D):
        Q=[(x*n,y*n) for x,y in P]; E=list(zip(Q,Q[1:]+Q[:1]))
        H.append(Counter(u*x+v*y for x in range(n*min(x for x,y in P),n*max(x for x,y in P)+1)
                         for y in range(n*min(y for x,y in P),n*max(y for x,y in P)+1)
                         if all(cross(a,b,(x,y))>=0 for a,b in E)))
    for w in factors:H=multiply(H,w)[:-1]
    kept=[]
    for w in factors:
        T=divide(H,w)
        if T is None:kept.append(w)
        else:H=T
    return kept,H
if __name__=='__main__':
    rng=random.Random(855); counts=Counter()
    for _ in range(500):
        P=hull([tuple(rng.randrange(5) for j in range(2)) for i in range(rng.randrange(3,10))])
        if len(P)<3:continue
        for u,v in [(1,0),(0,1),(1,1),(1,2),(2,1)]:
            kept,H=check(P,u,v)
            bad=any(c<0 for h in H for c in h.values())
            counts[len(kept),bad]+=1
            if len(kept)==3 and bad:
                print(P,(u,v),kept,H,flush=True)
                break
        else:continue
        break
    print(counts)
