#!/usr/bin/env python3
from collections import Counter
from itertools import product
from math import comb, factorial, prod

def cycle_types(r, lo=1):
    if r==0:
        yield ()
    for k in range(lo,r+1):
        for tail in cycle_types(r-k,k):
            yield (k,)+tail

def constraints(n, word, lam):
    # Labels 0..m-1 are fixed; others introduced in first-occurrence order.
    m=1+sum(lam)
    ends=[0]
    for k in lam:
        p=len(ends)
        ends += list(range(p+1,p+k))+[p]
    maps={}
    k=len(word)
    def dfs(i,j,x,b):
        if i==m:
            return prod(range(n-b+1,n-m+1))*n**(2*n-len(maps))
        if j==k:
            if x!=ends[i]:
                return 0
            return dfs(i+1,0,i+1,b)
        p=word[j],x
        if p in maps:
            return dfs(i,j+1,maps[p],b)
        cand=range(min(n,b+1)) if j+1<k else (ends[i],)
        total=0
        for y in cand:
            maps[p]=y
            total+=dfs(i,j+1,y,b+(y==b))
        del maps[p]
        return total
    return dfs(0,0,0,m)

def count(n, word):
    ans=0
    for r in range(n):
        for lam in cycle_types(r):
            central=prod(k**a*factorial(a) for k,a in Counter(lam).items())
            weight=comb(n-1,r)*factorial(r)//central
            ans+=(-1)**len(lam)*weight*constraints(n,word,lam)
    return n*ans

def brute(n, words):
    ans=[0]*len(words)
    functions=list(product(range(n),repeat=n))
    for aa in product(functions,repeat=2):
        for k,word in enumerate(words):
            f=list(range(n))
            for c in word:
                A=aa[int(c=='B')]
                f=[A[x] for x in f]
            x=0
            for _ in range(n):
                x=f[x]
            if f[x]!=x: continue
            seen={x}
            for i in range(n):
                y=i; trail=set()
                while y not in seen and y not in trail:
                    trail.add(y);y=f[y]
                if y not in seen: break
                seen |= trail
            else:
                ans[k]+=1
    return ans

if __name__=='__main__':
    words=['A','AB','AAB','AABB','AAABB','AABAB','ABAB','AABBAB']
    for n in range(1,5):
        val=[count(n,w) for w in words]
        assert val==brute(n,words),(n,val,brute(n,words))
        assert val[1]==(2*n-1)*n**(2*n-2)
        print(n,dict(zip(words,val)),flush=True)
    for n in [5,6]:
        print(n,{w:count(n,w) for w in ['AABB','AABAB']},flush=True)
