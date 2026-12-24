# Ordinary three-dimensional Sylvester–Blaschke for homothetic frusta

For a three-dimensional convex body \(K\), let
\[
 M(K)=\mathbb E|\operatorname{conv}(X_0,X_1,X_2,X_3)|/|K|
\]
for four iid uniform points. A homothetic frustum is the convex hull of two planar homothetic convex bodies in distinct parallel planes, with nonnegative homothety ratios (one may be a point). The planar bodies are otherwise arbitrary and their center displacement need not be vertical.

**Theorem.** Every three-dimensional homothetic frustum satisfies
\[
 M(K)\le M(\Delta)=\frac{13}{720}-\frac{\pi^2}{15015},
\]
with equality only for a tetrahedron. This is the ordinary unanchored first moment, equivalently five-point convex position; it is separate from the fixed-floor comparison and is not the unrestricted three-dimensional conjecture.

The exact tetrahedral constant is Buchta–Reitzner, [J. Reine Angew. Math. 536 (2001), 1–29](https://doi.org/10.1515/CRLL.2001.050), and the ball constant \(M(B)=9/715\) is Miles's formula, e.g. [Reichenwallner–Reitzner, Theorem 4](https://arxiv.org/pdf/1601.07295#page=4). Saroglou's planar parallel-chord maximizer principle is used below with full attribution. The scoped claim is not new for the isolated endpoint tetrahedron or the previously covered subfamilies. The unresolved comparison of arbitrary three-dimensional bodies is the cited classical problem. Focused primary searches did not locate the full homothetic-frustum result.

## 1. Reduction to a triangular base, including equality

By an affine shear and (if needed) interchanging the bases, take
\[
 K_\eta(F)=\{(\gamma(y)u,y):0\le y\le1,\ u\in F\},\qquad
 \gamma(y)=1-(1-\eta)y,\quad 0\le\eta\le1.
\]
At fixed \(\eta\), the map \(F\mapsto M(K_\eta(F))\) is continuous and invariant under all nonsingular planar affine maps: the translation part of a base map is multiplied by \(\gamma(y)\), itself affine in \(y\), hence extends to an affine map of the ambient three-space.

Any planar parallel-chord motion in a direction \(w\) lifts to a true parallel-chord motion of \(K_\eta(F)\) in direction \((w,0)\), with speed \(\gamma(y)\beta(\pi_{w^\perp}x/\gamma(y))\) at \((x,y)\), where \(\beta\) is the planar speed. This agrees on horizontal fibers; top apex if present is fixed. The map preserves volume, and signed tetrahedral determinants on each fixed sample are affine in the motion parameter because every displacement is parallel to one direction. The normalized expected absolute determinant is convex in the parameter. If the original speed is nonaffine, so is the lifted speed on its two-dimensional projection, by restricting to an interior horizontal height. It is continuous in the interior there. A nonaffine function on an open convex planar set is nonaffine on some arbitrarily small interior disk, else local affine formulas agree and propagate. Choose four projected points in such a disk with the determinant of their augmented speed graph nonzero. The disk can be chosen small enough that all four actual sample lifts may be taken at one common coordinate in the moving direction, inside the body. The determinant at time zero is then \(U=0\) while its slope \(W\ne0\). For any sufficiently small signed increment \(t\), a positive-measure open neighborhood has \(|U|<|tW|\), giving strict midpoint convexity on integration. Thus the functional is not constant on any nonaffine parallel-chord motion around zero.

[Saroglou, *Characterizations of Extremals for some Functionals on Convex Bodies*, Theorem 3.1](https://doi.org/10.4153/CJM-2010-062-2) now gives that the only maximizing planar bases are triangles. One can obtain the non-strict comparison on its own by the polygon ear slides of Campi–Colesanti–Gronchi, continued until a triangle, and polygonal approximation, but the cited general principle also supplies uniqueness for arbitrary bases. It remains to compare triangular frusta with \(\Delta\), with strict inequality for every \(0<\eta\le1\).

## 2. Small cuts of the tetrahedron: \(\eta\le77/200\)

Use the containing pyramid \(\Delta\) with volume normalized to one, apex \(v=0\), and opposite facet \(F\) in the plane \(y=1\) (the base can be scaled horizontally to volume-normalize). A uniform point is \(rY\) with \(Y\) uniform on \(F\) and independent \(r\) of density \(3r^2\) on \([0,1]\). The frustum discards \(r<\eta\), of mass \(a=\eta^3\). Write \(\psi(x)=\mathbb E|\operatorname{conv}(x,X_1,X_2,X_3)|\) for the pyramid law. At \(v\), the apex-based determinant factor is the base triangle area ratio times \(\prod r_i\); the classical planar triangle mean \(1/12\) gives \(\psi(v)=(3/4)^3/12=9/256\).

For a fixed \(Y\in F\), let \(\lambda_i\) be its real affine barycentric coordinates relative to the three iid base points \(Y_i\); this triangle is nondegenerate almost surely. With \(D_v\) the signed oriented volume relative to the apex,
\[
 D_{sY}=D_v\left(1-s\sum_{i=1}^3\lambda_i/r_i\right).
\]
Weight by \(|D_v|\). Conditional on the \(Y_i\), the \(r_i\) become independent with density \(4r^3\), each with reciprocal mean \(4/3\), while \(\sum\lambda_i=1\). Jensen (or \(|x|\ge x\)) gives \(\psi(sY)\ge (9/256)(1-4s/3)\). This conditional argument does not require the barycentric coordinates themselves to have integrable absolute values without the determinant weight. Averaging over the removed cap gives conditional mean \(\ge (9/256)(1-\eta)\).

For clarity, the tangent principle used twice in this proof is as follows. On finite positive measures \(\mu\) let \(D(\mu)\) be the unnormalized four-slot integral of absolute tetrahedral volume. It is four times the volume of the lift zonoid with generator measure \((1,x)_*\mu\), via the ordinary zonotope determinant formula and weak approximation, so \(D^{1/4}\) is concave and one-homogeneous by Brunn–Minkowski. At a positive-volume law its tangent bound is
\[
 D(\nu)\le D(\mu)\left(\frac{\int\psi_\mu\,d\nu}{D(\mu)}\right)^4
\]
for every finite positive \(\nu\), where \(\psi_\mu\) integrates the other three slots of the kernel against \(\mu\). Apply with \(\mu\) uniform on \(\Delta\) and \(\nu=\mu\) restricted to the retained frustum; since its uniform probability law is \(\nu/(1-a)\), the desired normalized mean is \(D(\nu)/(1-a)^5\). It is therefore strictly less than \(M(\Delta)\) if
\[
 \frac9{256}(1-\eta)>M(\Delta)\frac{1-(1-\eta^3)^{5/4}}{\eta^3}.
\]
The rightmost ratio is \((5/4)\int_0^1(1-\eta^3 t)^{1/4}\,dt\le(5/4)(1-\eta^3/8)\). The difference between \((9/256)(1-\eta)\) and this upper bound times \(M(\Delta)\) is decreasing on \([0,77/200]\), since \(M(\Delta)<1/50\) and \((5/4)\cdot3\eta^2/8<1/2\). At the right endpoint it is positive even on replacing \(M(\Delta)\) by the rational upper bound \(13/720-(333/106)^2/15015\); see the exact replay. The case \(\eta=0\) is exactly \(\Delta\).

## 3. Whitened ball tangent in the intermediate range

From now on \(F\) is the equilateral triangle of circumradius one centered at zero. Put
\[
 g=1-(1-\eta)y,\quad D=\int_0^1g^2dy,\quad I_4=\int_0^1g^4dy,\quad
 N_i=\int_0^1 y^i g^2dy,\quad V=N_2D-N_1^2.
\]
Uniform sampling has \(y\)-density \(g^2/D\) and independent \(U\) uniform on \(F\); the horizontal sample is \(gU\). Write \(T=|U|^2\). The planar covariance of \(U\) is \(I/8\) and its mixed covariance with \(y\) vanishes by centering. After affine whitening to covariance \(I/5\) and mean zero, the squared radius of a uniform sample is
\[
 Q=\frac{8D}{5 I_4}g^2 T+\frac{(Dy-N_1)^2}{5V}.
\]
The homogeneous covariance-to-volume factor is
\[
 L_K^3=\frac{\sqrt{\det\operatorname{Cov}(K)}}{|K|}
      =\frac{I_4\sqrt V}{\sqrt{108}\,D^3},
 \qquad L_B^3=\frac{3}{4\pi\,5^{3/2}} .
\]
Indeed \(|F|=3\sqrt3/4\), \(|K|=|F|D\), each horizontal variance is \(I_4/(8D)\), and the vertical variance is \(V/D^2\).

Let \(F_B(x)\) be the radial one-point potential of a unit-ball law as a function of squared radius \(x\), up to a common positive constant. The affine Blaschke–Petkantschin formula on the other three points gives
\[
 F_B(x)=\int_0^1g_B(u\sqrt x)\,du,\qquad
 g_B(t)=\int_{-1}^1 |t-z|(1-z^2)^5 dz .
\]
Indeed the planar section base contributes two powers of its area (one determinant and one Jacobian), and there are three section integrations, giving five factors of its squared radius. Consequently, with \(C_0=512/693=\int_{-1}^1(1-z^2)^5 dz\),
\[
 F_B(x)=
 \begin{cases}
 \displaystyle\frac16+\sum_{j=0}^5\frac{2(-1)^j\binom5j}{(2j+1)(2j+2)(2j+3)}x^{j+1},&0\le x\le1,\\[6pt]
 \displaystyle\frac{C_0}2\left(\sqrt x+\frac1{13\sqrt x}\right),&x\ge1.
 \end{cases}
\]
The first case integrates \(g_B''(t)=2(1-t^2)^5\), with \(g_B(0)=1/6,\ g_B'(0)=0\), then integrates over \(u\). The second follows by integrating the symmetric absolute difference in the angular variable first, and using \(\int z^2(1-z^2)^5dz=C_0/13\). Its expectation under the unit-ball law is \(b=2048/6435\).

In exact analogy with \(\psi\) in §2, the lift-zonoid tangent at the ball gives, with matching covariance and with the frustum whitened,
\[
 M(K)\le \frac9{715}\frac{L_K^3}{L_B^3}\left(\frac{\mathbb EF_B(Q)}b\right)^4 .
\]
Also \(F_B\) is concave: in fact differentiation gives
\[
 F_B'(x)=\int_0^1 u^2\int_0^1 (1-xu^2v^2)_+^5\,dv\,du.
\]
From this formula \(F_B\) is \(C^6\) and \(F_B^{(6)}\le0\), by differentiating five more times under the integral with a moving cutoff of measure zero. In particular the degree-five Hermite polynomial \(P\) matching both value and derivative at \(x=1/4,1,9/4\) majorizes \(F_B\) on all \(x\ge0\), by the standard repeated-node interpolation remainder of order six (the product of the three squared differences). Its coefficients from constant to leading are
\[
 \frac{24645821773}{147603456000},\
 \frac{657518896687}{1992646656000},\
 -\frac{55621976827}{362299392000},\
 \frac{24078654661}{332107776000},\
 -\frac{731627477}{35582976000},\
 \frac{21902003}{8895744000}.
\]
Write \(C=5I_4V\), and let \(N=D C^5\,\mathbb EP(Q)\). It is a polynomial in \(\eta\), computable exactly:
\[
 N=\int_0^1 g^2\,\mathbb E_T\left[\sum_{j=0}^5 p_j C^{5-j}
   (8 D V g^2 T+I_4(Dy-N_1)^2)^j\right]dy.
\]
The moments of \(T\) through degree five are \(1,1/4,1/10,29/560,11/350,13/616\) from \(T=(3\sum\lambda_i^2-1)/2\) with a uniform triangular barycentric vector. In particular no numerical quadrature is used.

Set \(m_-=13/720-(355/113)^2/15015\) and \(c=(12/143)^2(5/108)(355/113)^2\); the rational inequalities \(333/106<\pi<355/113\) suffice. Squaring the nonnegative tangent upper bound, since \(P\ge F_B>0\), shows that the comparison follows from the strict positivity of
\[
 m_-^2 b^8 D^{14} C^{40}-c I_4^2 V N^8
\]
on \([77/200,11/20]\). All 349 Bernstein coefficients on this interval are strictly positive in the exact replay below.

## 4. Larger cuts

When \(\eta\in[11/20,1]\), the covariance-only version of the same tangent suffices. For each curve radius, the polar law is \(Q=(R\rho)^2\), with \(R\) independent of the cone direction and density \(3R^2\); whitening gives \(\mathbb E\rho^2=1\), since both covariance traces match the unit ball. Jensen in the concave \(F_B\) gives \(\mathbb EF_B(Q)\le b\). It now suffices that
\[
                       m_-^2 D^6 - c I_4^2 V>0.
\]
All 13 Bernstein coefficients of this degree-12 polynomial are strictly positive on \([11/20,1]\) in the same exact replay. The formula for \(g,D,N_i,V,I_4\) remains valid at \(\eta=1\) by using \(y\) rather than \(\gamma(y)\) as the vertical coordinate.

## 5. Exact rational replay

The six angular moments in the script use \(\mathbb E\prod\lambda_i^{a_i}=2!\prod a_i!/(2+\sum a_i)!\). For a degree-\(n\) polynomial whose coefficients in the rescaled variable \(t\in[0,1]\) are \(a_j\), its Bernstein coefficient of degree \(n\) at index \(i\) is \(\sum_{j\le i} a_j {i\choose j}/{n\choose j}\). Hence each asserted positive coefficient is an exact certificate on a whole interval.

```python
import sympy as s
from math import comb, factorial
x,y,z,t=s.symbols('x y z t')
Q=s.Rational
mlo=Q(13,720)-(Q(355,113))**2/15015
mhi=Q(13,720)-(Q(333,106))**2/15015
a=Q(77,200)
assert Q(9,256)*(1-a)>mhi*Q(5,4)*(1-a**3/8)
Fpoly=Q(1,6)+sum(Q(2*(-1)**k*comb(5,k),(2*k+1)*(2*k+2)*(2*k+3))*x**(k+1) for k in range(6))
Fhigh=Q(256,693)*(s.sqrt(x)+1/(13*s.sqrt(x)))
FB=s.integrate(3*y*y*Fpoly.subs(x,y*y),(y,0,1))
coef=s.symbols('p:6')
pred=sum(c*x**j for j,c in enumerate(coef))
eq=[]
for u,F in [(Q(1,4),Fpoly),(s.S.One,Fpoly),(Q(9,4),Fhigh)]:
 for j in (0,1):
  eq.append(s.diff(pred-F,x,j).subs(x,u))
res=s.solve(eq,coef);P=s.Poly(pred.subs(res),x)
assert FB==Q(2048,6435)
def mm(j):
 return sum(Q(comb(j,l)*(-1)**(j-l)*3**l*2*factorial(l),2**j*factorial(2*l+2))*sum(
   factorial(2*a)*factorial(2*b)*factorial(2*(l-a-b))//(factorial(a)*factorial(b)*factorial(l-a-b))
   for a in range(l+1) for b in range(l-a+1)) for l in range(j+1))
ang=[mm(j) for j in range(6)]
assert ang==[1,Q(1,4),Q(1,10),Q(29,560),Q(11,350),Q(13,616)]
g=1-(1-z)*y
def iy(p):
 a=s.Poly(p,y,domain='QQ[z]')
 return s.Poly(sum(v/Q(e[0]+1) for e,v in a.terms()),z,domain='QQ')
D=iy(g**2);I4=iy(g**4);N1=iy(y*g**2);N2=iy(y**2*g**2);V=N2*D-N1**2
C=5*I4*V
GL=s.Poly(g**2,y,z,domain='QQ')
AA=s.Poly(8*D.as_expr()*V.as_expr()*g**2,y,z,domain='QQ')
BB=s.Poly(I4.as_expr()*(D.as_expr()*y-N1.as_expr())**2,y,z,domain='QQ')
CC=s.Poly(C.as_expr(),y,z,domain='QQ')
numer=s.Poly(0,y,z,domain='QQ')
for j in range(6):
 for i in range(j+1):
  numer += P.nth(j)*comb(j,i)*ang[i]*(AA**i)*(BB**(j-i))*(CC**(5-j))
N=iy((numer*GL).as_expr())
K=Q(12,143)**2*5/108*(Q(355,113))**2
f5=mlo**2*FB**8*D**14*C**40-K*I4**2*V*N**8
f0=mlo**2*D**6-K*I4**2*V
assert f5.degree()==348 and f0.degree()==12
def bernstein_values(p,a,b):
 n=p.degree()
 A=s.Poly(a+(b-a)*t,t,domain='QQ')
 g=s.Poly(0,t,domain='QQ')
 for c in p.all_coeffs():g=g*A+c
 q=[g.nth(i)/comb(n,i) for i in range(n+1)]
 return [sum(q[j]*comb(i,j) for j in range(i+1)) for i in range(n+1)]
for h,u,v in [(f5,Q(77,200),Q(11,20)),(f0,Q(11,20),s.S.One)]:
 B=bernstein_values(h,u,v)
 print('degree',h.degree(),'number nonpositive',sum(int(bool(u<=0)) for u in B),'min/max',float(min(B)/max(B)),flush=True)
 assert all(u>0 for u in B)
```
