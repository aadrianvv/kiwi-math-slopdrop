from collections import deque,Counter,defaultdict
from itertools import product
from math import ceil,isqrt
def bfs(m,d,directed):
    o=(0,)*(2*d+1); D={o:0}; q=deque([o])
    while q:
        p=q.popleft()
        for i in range(2*d):
            for e in ((1,) if directed else (-1,1)):
                v=list(p); v[i]=(v[i]+e)%m
                if i>=d: v[-1]=(v[-1]+e*p[i-d])%m
                v=tuple(v)
                if v not in D: D[v]=D[p]+1;q.append(v)
    return Counter(D.values())

def budget(n,k):
    if n==0:
        yield ()
    else:
        for i in range(k+1):
            for w in budget(n-1,k-i):
                yield (i,)+w

def lifts(n,k):
    if n==0:
        yield ()
    else:
        for i in range(-k,k+1):
            for w in lifts(n-1,k-abs(i)):
                yield (i,)+w

def F(a,b,k):
    j=max(0,min(k,(b+k-a)//2))
    return (a+j)*(b+k-j)

def count(m,d,r,directed):
    balls=defaultdict(set)
    if directed:
        for p in budget(2*d,r):
            u=tuple(x%m for x in p)
            z=sum(p[i]*p[i+d] for i in range(d))
            balls[u].update(range(min(m,z+1)))
    else:
        reps={}
        for p in lifts(2*d,r):
            u=tuple(x%m for x in p)
            k=(r-sum(map(abs,p)))//2
            s=sum(p[i]*p[i+d] for i in range(d))
            a=[(abs(p[i]),abs(p[i+d])) for i in range(d)]
            w=sum(x*y for x,y in a)+2*max(F(x,y,k)-x*y for x,y in a)
            su=sum(u[i]*u[i+d] for i in range(d))
            key=(u,((s-su)//m)%2)
            if key not in reps or w>reps[key][0]:
                reps[key]=(w,(s-w)//2)
        for (u,_),(w,z) in reps.items():
            balls[u].update((z+i)%m for i in range(min(m,w+1)))
    return sum(map(len,balls.values()))

for d,max_mod in [(1,17),(2,6),(3,3)]:
    for m in range(2,max_mod+1):
        for directed in (False,True):
            b=bfs(m,d,directed); acc=0
            for r in range(max(b)+1):
                acc+=b[r]
                assert acc==count(m,d,r,directed),(m,d,directed,r,acc)
            assert acc==m**(2*d+1)
        print(d,m,'matches BFS in both generator conventions',flush=True)
