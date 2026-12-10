from bisect import bisect_left
from itertools import permutations
from math import factorial
from fractions import Fraction

def lis(a):
 t=[]
 for x in a:
  i=bisect_left(t,x)
  if i==len(t): t.append(x)
  else:t[i]=x
 return len(t)

def direct_stats(a):
 L=lis(a);n=len(a)
 first=[i for i in range(n) if 1+lis([v for v in a[i+1:] if v>a[i]])==L]
 R=first[-1]+1
 M=min(a[i] for i in first)
 V=max(a[i] for i in first)
 essential=sum(lis(a[:i]+a[i+1:])==L-1 for i in range(n))
 return L,R,M,V,essential

if __name__=='__main__':
    old_m=None;old_R=None;cases=0
    for n in range(1,9):
        L=R=M=V=E=0
        for a in permutations(range(1,n+1)):
            l,r,m,v,e=direct_stats(a)
            if n>=2:
                assert lis(a[:-1])+lis(a[1:])>=l+lis(a[1:-1])
            if n<=6:
                delta=[]
                add=tuple(x+1 for x in a)
                for k in range(n+1):
                    delta.append(lis(add[:k]+(1,)+add[k:])==l+1)
                assert delta==[k<r for k in range(n+1)]
            L+=l;R+=r;M+=m;V+=v;E+=e;cases+=1
        assert R==V
        if n>1:
            assert Fraction(R, factorial(n))>0
            assert old_R==Fraction(n)*(Fraction(L,factorial(n))-old_m)
            assert old_R==Fraction(E,factorial(n))
        old_R=Fraction(R,factorial(n));old_m=Fraction(L,factorial(n))
        print(n,'mean M',Fraction(M,factorial(n)),'mean R',old_R)
    print(cases,'permutations checked')
