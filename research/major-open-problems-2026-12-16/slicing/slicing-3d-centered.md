# Centered polygons with controlled edge means in 3D slicing

**Companion to the 3D ribbon argument, independent of any high-edge exclusion.** In the same isotropic normalization $q(x)=|x|^2-5$, $g(z)=(1+z)^{-3/2}$, suppose $F$ is a facet centered at the foot $C$ of the perpendicular from the origin, with
\[
 E_Fq=0,\qquad 0\le q(v)\le5\text{ at every vertex},\qquad
 E_eq\le5/3\text{ on every edge }e\text{ of }F .
\]
Here it suffices that $C$ belongs to the relative interior of $F$; no symmetry of $F$ is required. Then
\[
                     E_Fg(q/5)<9/8<5\sqrt5\pi/(18\sqrt3).
\]
In particular this applies at a symmetric local maximizer to every centrally symmetric polygonal facet with the indicated edge means. Indeed writing $x=C_0+y$ about the facet's symmetry center, stationarity $E_F yq=0$ yields $E_F yy^\top C_0=0$, so $C_0$ is the perpendicular foot. The upper vertex bound is the isotropic radius estimate. For the lower bound, if $q(v)<0$, cutting off tiny caps at the opposite exposed vertices $\pm v$ increases the objective: the first-order term in the deleted volume is minus the integral of $q$ over the caps, divided by $|K|$, with error quadratic in the deleted volume by smoothness of the log determinant and log volume. This contradicts local maximality.

Put $a=(5-|C|^2)/5=E_F|x-C|^2/5\ge0$. Decompose $F$ into triangles with common apex $C$ and opposite sides the edges $e$. Weight each edge by the corresponding triangle area divided by $|F|$. Given the edge, put $p=q(v_1)/5$, $r=q(v_2)/5$ for its endpoints, $m=E_eq/5$, $L=|v_1-v_2|^2/5$. At a uniform point on the edge,
\[
 Z(t)=(1-t)p+tr-Lt(1-t),\quad 0\le t\le1,\qquad L=3(p+r)-6m .
\]
At a uniform point on its triangle,
\[
                      q/5=-(1-Y)a+YZ(t)
\]
where $Y,t$ are independent uniform variables on $[0,1]$: use radius $\sqrt Y$ from $C$, noting $C$ is perpendicular to the plane directions. Thus $E_Fq/5=(-a+\sum_e w_em_e)/2=0$, so $\sum_e w_e m_e=a$ and $a\le1/3$.

Write $A(a,p,r,m)$ for the triangle average of $g(q/5)$. We prove
\[
                         A-c(a-m)<9/8
\]
with $c=3/4$ on $0\le a\le1/5$ and $c=21/20$ on $1/5\le a\le1/3$. The choice can be made uniformly over all the edges of a fixed facet, hence $\sum_e w_e c(a-m_e)=0$ exactly.

On each of the two specified intervals for $a$, enlarge the feasible set to the rational polytope
\[
       0\le p,r\le1,\quad m\le1/3,\quad L\ge0,\quad
       Z(1/4),Z(1/2),Z(3/4)\ge-a.
\]
This is a relaxation because on the actual edge $Z(t)+a=|x(t)-C|^2/5\ge0$. Its midpoint inequality implies $L\le16/3$, so it is bounded. Even at artificial points of the polytope, $Z(t)\ge-a-L/64\ge-5/12$: if the quadratic minimum is interior, compare it with the nearest quarter-grid point, at distance at most $1/8$. The endpoints are nonnegative. Consequently $A-c(a-m)$ is well-defined and convex in the four variables on the entire polytope, since its argument in $g$ is affine in them. It suffices to check the vertices.

Integrating first in $Y$, the integrand remaining in $t$ is
\[
           2/(uv(u+v)),\quad u=\sqrt{1-a},\quad v=\sqrt{1+Z(t)} .
\]
On each of 1024 equal intervals use the exact quadratic minimum to lower bound $v$, then round $u,v$ down to multiples of $10^{-6}$ and round the resulting integrand up. The following standard-library Python code enumerates all intersections of four independent constraints, retains feasible ones up to swapping $p,r$, and checks the stated bound in exact rational arithmetic. Output pairs (number of vertices up to swap, floor of $10^6$ times maximum corrected upper bound) are $(15,1083765),(18,1115212)$. The letter q in the code denotes $r$.

```python
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

def vertices(a,b):
    H=[(1,0,0,0,a),(-1,0,0,0,-b),(0,1,0,0,0),(0,-1,0,0,-1),
       (0,0,1,0,0),(0,0,-1,0,-1),(0,0,0,-1,-F(1,3)),(0,1,1,-2,0)]
    for t in [F(j,4) for j in (1,2,3)]:
        H.append((1,(1-t)*(1-3*t),t*(3*t-2),6*t*(1-t),0))
    for A in combinations(H,4):
        M=[list(map(F,row)) for row in A]
        for i in range(4):
            j=next((j for j in range(i,4) if M[j][i]),None)
            if j is None: break
            M[i],M[j]=M[j],M[i]
            M[i]=[z/M[i][i] for z in M[i]]
            for j in range(4):
                if i!=j:
                    M[j]=[z-M[j][i]*w for z,w in zip(M[j],M[i])]
        else:
            y=tuple(row[4] for row in M)
            if y[1]>=y[2] and all(sum(z*w for z,w in zip(y,h))>=h[4] for h in H):
                yield y

def upper(a,p,q,m):
    d=10**6
    N=1024
    L=3*(p+q)-6*m
    u=isqrt(int((1-a)*d*d))
    h=(L+p-q)/(2*L) if L else (0 if q>=p else 1)
    total=0
    for i in range(N):
        t=min(max(F(i,N),h),F(i+1,N))
        z=(1-t)*p+t*q-L*t*(1-t)
        assert z>=-F(2,5)
        v=isqrt(int((1+z)*d*d))
        total+=1+2*d**4//(u*v*(u+v))
    return F(total,d*N)

for a,b,c in [(0,F(1,5),F(3,4)),(F(1,5),F(1,3),F(21,20))]:
    V=set(vertices(a,b))
    val=max(upper(x,p,q,m)-c*(x-m) for x,p,q,m in V)
    print(len(V), int(val*10**6))
    assert val<F(9,8)
```
