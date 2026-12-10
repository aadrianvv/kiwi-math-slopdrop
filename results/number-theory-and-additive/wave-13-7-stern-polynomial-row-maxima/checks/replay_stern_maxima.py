from fractions import Fraction
from itertools import product

def stern_row(t,n):
    row=[Fraction(1), t]
    for _ in range(1,n):
        out=[t*row[0]]
        for x,y in zip(row,row[1:]):
            out.extend((x+y,t*y))
        row=out
    return row

def greedy(t,n):
    x,y=Fraction(1),Fraction(0)
    for _ in range(n):
        x,y=sorted((x+y,t*x),reverse=True)
    return x,y

def descent(t,n):
    i,u,v=1,Fraction(1),t
    for _ in range(1,n):
        i,u,v=(2*i,t*u,u+v) if u>=v else (2*i+1,u+v,t*v)
    return i,u,v

ratios=sorted({Fraction(a,b) for a,b in product(range(1,15),repeat=2)}
              | {Fraction(199,100),Fraction(19999,10000),Fraction(159,100),
                 Fraction(161,100),Fraction(163,100),Fraction(20001,10000)})
pairs=0
for t,n in product(ratios,range(1,12)):
    row=stern_row(t,n)
    x,y=greedy(t,n)
    i,u,v=descent(t,n)
    j=i-2**(n-1)
    assert row[j:j+2]==[u,v] and sorted((u,v),reverse=True)==[x,y]
    assert x==max(row)
    for a,b in zip(row,row[1:]):
        assert max(a,b)<=x and min(a,b)<=y
        pairs+=1

# Separate weighted brute digit sums; do not use the Stern recursion.
for t,n in product((Fraction(1,9), Fraction(5,3), Fraction(199,100),
                    Fraction(2), Fraction(10,3)), range(1,9)):
    weights={}
    for digits in product(range(3),repeat=n):
        val=sum(d<<i for i,d in enumerate(digits))
        weights[val]=weights.get(val,0)+t**digits.count(1)
    assert max(weights.values())==greedy(t,n)[0]
print(f"{len(ratios)*11} exact row checks, {pairs} adjacent domination checks, 40 direct digit-law comparisons passed")
