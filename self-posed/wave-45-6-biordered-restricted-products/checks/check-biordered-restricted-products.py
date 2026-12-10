from itertools import combinations, permutations
from functools import reduce
from random import Random

def mul(a,b):
    x,y,z=a;u,v,w=b
    return (x+u,y+v,z+w+x*v)
one=(0,0,0)
def inv(a):
    x,y,z=a
    return (-x,-y,x*y-z)
def prod(a):return reduce(mul,a,one)
def left(a,b):return mul(a,inv(b))
def right(a,b):return mul(inv(b),a)
def check(a,k,allorders=True):
    assert len(set(a))==len(a) and list(a)==sorted(a)
    n=len(a)
    R=k*(n-k)+1
    tuples=list(combinations(a,k))
    got=len({prod(t) for t in tuples})
    g=[right(y,x) for x,y in zip(a,a[1:])]
    h=[left(y,x) for x,y in zip(a,a[1:])]
    if k in (1,n-1,n):ok=True
    elif (n,k)==(4,2):ok=g[0]==h[2]
    elif (n,k)==(5,2):ok=g[0]==g[1]==h[2]==h[3]
    elif (n,k)==(5,3):ok=g[0]==h[1]==h[2] and g[1]==h[3]
    else:ok=len(set(g+h))==1
    assert got>=R and (got==R)==ok,(n,k,a,got,ok)
    if allorders:
        got2=len({prod(v) for t in tuples for v in permutations(t)})
        commute=all(mul(x,y)==mul(y,x) for x,y in combinations(a,2))
        assert got2>=R and (got2==R)==(ok and (k==1 or commute))

a=(0,1,0);g=(1,0,0)
assert mul(a,g)!=mul(g,a)
X=(a,mul(a,g),prod([a,g,g]),prod([g,a,g,g]),prod([g,g,a,g,g]))
Y=(mul(a,inv(g)),a,mul(g,a),prod([g,g,a]),prod([inv(a),g,a,g,g,a]))
assert len({prod(t) for t in combinations(X,2)})==7
assert len({prod(t) for t in combinations(Y,3)})==7
check(X,2);check(Y,3)
rng=Random(483515)
ground=[(i,j,(i+j)**2%4) for i in range(-1,2) for j in range(-1,2)]
count=2
for n in range(2,8):
    for A in combinations(ground,n):
        for k in range(1,n+1):
            check(A,k,allorders=(n<=6));count+=1
for n in range(4,11):
    for _ in range(40):
        A=sorted(set(tuple(rng.randint(-3,3) for _ in range(3)) for _ in range(n)))
        for k in range(1,len(A)+1):
            check(A,k,allorders=(len(A)<=6));count+=1
    A=[(i,0,0) for i in range(n)]
    for k in range(1,n+1):check(A,k,allorders=(n<=6));count+=1
print(count,'exact ordered Heisenberg product tests')
