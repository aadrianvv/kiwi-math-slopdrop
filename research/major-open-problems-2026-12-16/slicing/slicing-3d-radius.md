# A sharp radius test for centrally symmetric planar facets

**Lemma.** Let $F=-F$ be a planar convex polygon, $R=\max_F|x|$, $p$ a point realizing that maximum, and $\mu=E_F|x|^2$ for uniform area measure. Suppose just the one test
\[
 E_F\left[(|x|^2-\mu)\,|\langle x,u\rangle|\right]\ge0,\qquad
                    u\perp p,\quad |u|=1.                      \tag{1}
\]
Then $\mu\ge R^2/4$. This is sharp under (1): take the diamond with vertices $(\pm1,0),(0,\pm1/\sqrt2)$. Direct integration gives $\mu=1/4$ and equality in (1). No claim is made that this diamond occurs at a local maximum.

**Application.** A centrally symmetric facet of a centrally symmetric 3D polytope locally maximizing the isotropic constant among all centrally symmetric bodies satisfies (1), in coordinates centered at the facet center after normalizing the body to covariance $I$. In fact that center is the perpendicular foot by affine stationarity, and $q=|X|^2-5$ on the facet becomes $|x|^2-\mu$. Move the facet inward by $\varepsilon|\langle x,u\rangle|$ and its opposite by reflection, $\varepsilon>0$. This is admissible by replacing each plane with two halfspaces as the displaced height is a minimum of two affine functions; retain all other halfspaces. The right derivative of the objective $\log\det\int_K XX^\top-5\log |K|$ is minus the integral of $q$ times the prescribed inward speed divided by $|K|$, summed over the two faces. To see there is no missing edge term, integrate radially from zero. On directions landing in relative facet interiors the active old facet alone controls the first variation, with the usual radial-to-normal Jacobian $r^2\,d\omega=\langle n,X/|X|\rangle\,dA$. All radial differences are uniformly $O(\varepsilon)$ by sandwiching the moved body between $K$ and $(1-C\varepsilon)K$ (positive support distances and bounded speeds). Directions hitting old edges are null. Dominated convergence gives the formula and the right derivative is nonpositive, proving (1).

Consequently any centered side facet above a high-edge ribbon of the [3D reduction](slicing-3d-ribbon.md) has squared support distance $h^2<40/9$: for its transverse half-length $s$, projection radius squared $r=h^2+s^2$, and vertex fiber heights $\pm t\pm b$, use
\[
  5-h^2\ge\frac{s^2+(t+b)^2}{4}>
                  \frac{20/3-h^2}{4}
\]
from the high-edge inequality $r+t^2+b^2/3>20/3$ ($t,b\ge0$). This does not by itself close the irregular projection branch.

## 1. One-dimensional reduction

Scale $R=1$ and take $p=(1,0)$. At vertical coordinate $Hy$, $0\le y\le1$, $H$ the vertical support distance, write the horizontal section as $[-g(y),f(y)]$. The functions $f,g$ are concave piecewise affine, each with value 1 at 0, and nonincreasing since no coordinate exceeds 1 in absolute value. They need not be positive individually. Put $w=(f+g)/2$ and define all integrals below on $[0,1]$:
\[
 W=\int w,\quad P=\int yw,\quad D=\int y^2w,\quad Q=\int y^3w,\qquad
 U(y)=\frac{f^3+g^3}6-\frac{w}4,\quad T=\int U,\quad S=\int yU.
\]
By central symmetry and integration of the horizontal variable, with $\delta=\mu-1/4$,
\[
                 T=\delta W-H^2 D,\qquad
                 S+H^2 Q-\delta P\ge0.
\]
Thus $DS-TQ+\delta(WQ-PD)\ge0$ and $WQ-PD>0$ by strict positive covariance of $y$ and $y^2$ under the normalized density $w/W$. If $\delta<0$ we obtain $T<0$ and $DS-TQ>0$.

## 2. Signed hinge certificate

For $0\le t<1$ let $h_t(y)=(y-t)_+/(1-t)$ and set $h_1=0$. The pair $(f,g)$ is a convex combination of the two types
\[
 L_0(t)=(1-2h_t,1),\qquad L_1(t)=(1,1-2h_t).
\]
Indeed decompose $1-f,1-g$ into positive hinges using their nonnegative initial slopes and subsequent upward slope jumps. The total coefficients of the normalized hinges sum to $2-f(1)-g(1)\le2$, so divide by 2 and complete the probability mixture with $t=1$. Write $\eta=E[t(1-t)]/50$ in this mixture.

The certificate is the polynomial inequality
\[
                       DS-T(Q+\eta)\le0.                       \tag{2}
\]
This gives the contradiction $DS-TQ\le T\eta\le0$ above. The extra nonnegative correcting term $\eta$ is useful before polarization, not a change to the required test (1).

Here are definitions and a finite exact verification of (2). Sample four independent mixture elements. To polarize $(T,S)$ on any triple $I$, use the product of the three first components and the product of the three second components in the cubic terms, replacing $w$ in the linear term by the average of the three widths. Denote the resulting integrals with factors $y^k$ by $T_I^{(k)}$, $k=0,1$. To polarize $D,Q+\eta$ use one remaining element $i$ with its own width and its own $t_i(1-t_i)/50$. It is enough to show, for each quadruple, that
\[
  \sum_{i=0}^3 \big[D_i T_{I_i}^{(1)}
             -(Q_i+t_i(1-t_i)/50) T_{I_i}^{(0)}\big]\le0,
\]
where $I_i$ omits $i$: expectation is four times (2).

Sort the knots $t_0\le\cdots\le t_3$, and set $a_i=1-t_i=\prod_{j\le i}z_j$ with each $z_j\in[0,1]$. All integrals needed are polynomials in the four $z_j$. Indeed for nonempty $A$ of indices with $m=\max A$,
\[
 \int_0^1 y^k\prod_{i\in A}h_{t_i}(y)\,dy=
 \sum_{p=0}^k\sum_{B\subset A}
 \frac{(-1)^{p+|B|}\binom{k}{p}a_m^{p+1+|B|}}
 {(p+1+|B|)\prod_{i\in B}a_i}.
\]
Use $x=1-y$ and expand on $0\le x\le a_m$. After substitution of the $z_j$ all exponents are nonnegative, and knots equal to 1 are covered by continuity of the integrals. In the code, J computes this expression, T the triple integrals, and G the displayed polarized sum. Swapping the first and second components globally lets the first type be fixed as 0, leaving eight cases.

The final check expands each G in the tensor Bernstein basis on the unit cube. A monomial of multi-degree $a$ contributes to coefficient $b\ge a$ the factor $\prod_j\binom{b_j}{a_j}/\binom{d_j}{a_j}$ where $d$ is the coordinate degree. Nonpositive coefficients imply a nonpositive polynomial. For coefficients of indeterminate sign, bisect in $z_3$ and then $z_2$ at $1/2$ by the binomial de Casteljau formula (split). All resulting coefficients are nonpositive. Standard-library Python, exact rational arithmetic:

```python
from itertools import product
from math import comb
from fractions import Fraction as F
from functools import lru_cache
zero=(0,0,0,0)
def add(P,Q,k=1):
 for a,v in Q.items(): P[a]=P.get(a,0)+k*v
def mul(P,Q):
 T={}
 for a,x in P.items():
  for b,y in Q.items():
   u=tuple(i+j for i,j in zip(a,b))
   T[u]=T.get(u,0)+x*y
 return T
@lru_cache(None)
def J(k,S):
 if not S: return {zero:F(1,k+1)}
 m=max(S);P={}
 for p in range(k+1):
  for a in product(range(2),repeat=len(S)):
   d=p+1+sum(a)
   u=tuple((d if i<=m else 0)-sum(h for h,j in zip(a,S) if j>=i) for i in range(4))
   P[u]=P.get(u,0)+F((-1)**(d-1)*comb(k,p),d)
 return P
def G(s):
 def T(k,I):
  z={}
  for i in I:add(z,J(k,(i,)),F(1,12))
  add(z,J(k,()),-F(1,4))
  for p in [0,1]:
   for a in product(range(2),repeat=3):
    S=tuple(j for j,t in zip(I,a) if t)
    if all(s[j]==p for j in S):add(z,J(k,S),F((-2)**len(S),6))
  return z
 P={}
 for i in range(4):
  I=tuple(j for j in range(4) if i!=j)
  D=J(2,()).copy();add(D,J(2,(i,)),-1)
  Q=J(3,()).copy();add(Q,J(3,(i,)),-1)
  for d in [1,2]:
   u=tuple(d if j<=i else 0 for j in range(4))
   add(Q,{u:F(1 if d==1 else -1,50)})
  add(P,mul(T(1,I),D)); add(P,mul(T(0,I),Q),-1)
 return {u:v for u,v in P.items() if v}
def bern(P,extra=0):
 d=tuple(max(u[i] for u in P)+extra for i in range(4))
 T={}
 for a,v in P.items():
  for b in product(*(range(i,j+1) for i,j in zip(a,d))):
   z=v
   for i,j,k in zip(a,b,d):z*=F(comb(j,i),comb(k,i))
   T[b]=T.get(b,0)+z
 return d,T
def split(d,T,i):
 for h in (0,1):
  D={}
  for a in product(*(range(j+1) for j in d)):
   k=a[i] if h==0 else d[i]-a[i]
   D[a]=sum(comb(k,l)*T.get(a[:i]+(l+h*a[i],)+a[i+1:],0) for l in range(k+1))*F(1,2**k)
  yield D
for s in product(range(2),repeat=3):
 P=G((0,)+s)
 d,T=bern(P)
 Q=[T]
 for i in [3,2]:
  Q=[A for B in Q if max(B.values())>0 for A in split(d,B,i)]
  if not Q:break
 assert all(max(B.values())<=0 for B in Q)
 print(s,d,"ok")

```
