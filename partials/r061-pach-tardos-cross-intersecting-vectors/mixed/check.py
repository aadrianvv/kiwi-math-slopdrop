from itertools import combinations
from math import comb

def verify(m):
    sets=[sum(1<<j for j in c) for i in range(m+1) for c in combinations(range(m),i)]
    n=2**m
    F=lambda i,q=m:sum(comb(q,j) for j in range(i+1))
    for d in range(m+1):
        # Maximum compatible second initial segment for each first size.
        def allowed(delta):
            out=[n]
            for a in sets:
                out.append(min(out[-1],next((j for j,b in enumerate(sets) if (a|b).bit_count()>delta),n)))
            return out
        u=allowed(d); v=allowed(d-1)
        for w in [2,3,4,8,17]:
            mx=0
            for x in range(1,n+1):
                for z in range(x+1):
                    y=min(u[x],v[z]); t=min(y,v[x])
                    mx=max(mx,(x+w*z)*(y+w*t))
            i,j=d//2,(d+1)//2
            ball=(F(i)+w*F(i-1))*(F(j)+w*F(j-1))
            base=F((d-1)//2)*F(d//2) if d else 0
            if d and d%2==0:
                base=max(base,4*F((d-2)//2,m-1)**2)
            predicted=max(ball,(w+1)**2*base)
            assert mx==predicted,(m,d,w,mx,predicted)
for m in range(9):verify(m)
print("All 225 cases passed")
