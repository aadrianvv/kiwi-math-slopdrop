"""Verify the finite parameter inequalities in the ACZ proof, with exact rationals."""
from fractions import Fraction as Q
from functools import lru_cache

N = 4*255
c = [Q(1)]
for j in range(1, N+1):
    c.append(c[-1] * Q(2*j - 1, 2*j))

def lo(j):
    return 2*c[(j+2)//2]

f = [Q(1), Q(0)]
for j in range(2, N+1):
    f.append(max(lo(k)*f[j-k] for k in range(2, j+1)))

@lru_cache(None)
def extra(r):
    # At least one uncharged pivot
    two = max([f[i]*f[r-i] for i in range(2,r-1)] or [Q(0)])
    hit = max(c[(i+1)//2]*lo(r-i) for i in range(1,r+1))
    return max(two, (lo(r)+hit)/2)

@lru_cache(None)
def bound(a,r):
    h = (Q(5,8) if a < 6 else Q(9,16) if a < 8 else
         Q(17,32) if a < 9 else Q(33,64))
    return min(h,f[r],extra(r)) if a>r else min(h,f[r])

def verify(t):
    k = 1
    while (g := (1<<k)*c[t]) <= Q(25,64):
        D = 0
        while g*(1<<D)<1:
            D += 1
        for r in range(2,4*t):
            if min(f[r],Q(5,8))**2<g:
                continue
            for s in range(r,4*t-r):
                if min(f[r],Q(5,8))*min(f[s],Q(5,8))<g:
                    continue
                E=Q(3,2)*(f[r]*f[s]/g-1)
                if max(0,t-r-s-Q(3,2)*k-2*E)**2 > Q(7,20)*(r+s)*D:
                    continue
                for n in range(max(t,k+r+s),4*t-3):
                    if max(0,t-Q(n+k,2))**2 > Q(7,20)*(n-k)*D:
                        continue
                    for a in range(max(3,r),n-k-max(3,s)+1):
                        b=n-k-a
                        F,G=a-r,b-s
                        if F>n-a or G>n-b:
                            continue
                        if n-max(F,G)-Q(min(F,G),2)+E<t:
                            continue
                        if bound(a,r)*bound(b,s)>=g:
                            raise ValueError((t,n,a,b,k,r,s))
        k+=1

if __name__=="__main__":
    for t in range(9,256):
        verify(t)
    print("No feasible parameters for 9 <= t <= 255.")
