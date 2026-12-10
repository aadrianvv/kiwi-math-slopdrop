from math import comb
from functools import lru_cache

@lru_cache(None)
def u(r,n,i):
    if not 1<=i<=min(r,n-r): return 0
    return comb(n-i-1,i-1)*comb(n-2*i,r-i)

def defect(r,c,k,b):
    n=r+c; a=r-k; m=n-k-b; h=k+b
    lo=max(0,r-h); hi=min(m,r)
    ans=[0]*(min(r,c)+1)
    for s in range(lo, min(a,hi)):
        for i in range(1,len(ans)):
            ans[i]+=sum(u(s+1,m+1,i+1-l)*u(r-s,h+1,l) for l in range(1,i+1))
    for s in range(lo+1,min(a,hi-1)+1):
        for i in range(1,len(ans)):
            ans[i]+=sum(u(s,m,i-l)*u(r-s,h,l) for l in range(1,i))
    return ans

if __name__ == "__main__":
    checked=0
    for r in range(2,31):
        for k in range(1,r):
            for b in range(1,k+1):
                d=defect(r,r,k,b)
                assert d==defect(r,r,r-b,r-k), (r,k,b,d)
                for i in range(1,len(d)):
                    assert d[i]*2**(k-b) <= 2*b*b*(2*r)**(b-1)*u(r,2*r,i), (r,k,b,i)
                    if b==1:
                        a=r-k
                        assert d[i] == u(a,r+a,i)+u(a,r+a-1,i-1), (r,k,i)
                    checked+=1
    for r in range(2,20):
        for c in range(2,20):
            for k in range(1,r):
                for b in range(1,min(k,c-1)+1):
                    d=defect(r,c,k,b)
                    for i in range(1,len(d)):
                        assert d[i]*(r+c-2)**(k-b) <= 2*b*b*(r+c)**(b-1)*(r-1)**(k-b)*u(r,r+c,i), (r,c,k,b,i)
                        checked+=1
    print(f"Checked {checked} coefficients: cap bound, duality, and the b=1 formula.")
