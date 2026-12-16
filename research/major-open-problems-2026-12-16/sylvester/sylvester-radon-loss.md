# Radon losses for five points: exact reduction and sharp asymptotic extremizer

Research on the ordinary three-dimensional Sylvester–Blaschke problem, 16 December 2026. These formulas prove the endpoint of a comparison, **not** the full conjecture. No priority claim.

Let $K$ be any convex body in $\mathbb R^3$, $V=|K|$, $Y,Z_1,Z_2,Z_3$ independent uniform points of $K$, $T=\operatorname{conv}(Y,Z_1,Z_2,Z_3)$, and $D=|T|$. The target is
\[
 m(K)=E[D/V]\le m(\Delta)=13/720-\pi^2/15015
\]
for a tetrahedron $\Delta$ (the benchmark is due to [Buchta–Reitzner](https://doi.org/10.1515/crll.2001.050)). For $0\le q\le 1/2$ and $r_i>0$ with $\sum_{i=1}^3 r_i=1$, put
\[
 U=\sum r_i Z_i,\qquad
 L_K(q,r)=E\left[\frac DV\,\mathbf1\left\{\frac{U-qY}{1-q}\notin K\right\}\right],
 \qquad \bar L_K(q)=2\int_{r_1+r_2\le1,\ r_i\ge0} L_K(q,r)\,dr_1dr_2.
\]
Here $r_3=1-r_1-r_2$. In particular the loss uses the **original** uniform sample law with determinant weight $D/V$, not a conditional probability divided by $m(K)$.

## 1. Exact calibration

One has
\[
 145m(K)=1+60\int_0^{1/2}\frac{\bar L_K(q)}{(1-q)^4}\,dq
         =1+20 E\frac{|(2T-Y)\setminus K|}{V}. \tag{1}
\]
In particular proving $\bar L_K(q)\le\bar L_\Delta(q)$ on this compact interval would suffice. It would also suffice to prove it on hypothetical bodies satisfying $m(K)>m(\Delta)$.

For the proof, take a fifth independent point $X$. Almost surely every four points are affinely independent, and the unique affine dependence up to scale gives a Radon partition according to signs. A $1+4$ partition has probability $5m(K)$ by exchangeability, so the remaining $2+3$ case has probability $1-5m(K)$. The event that the two-side is exactly $\{X,Y\}$ and the normalized weight of $X$ is at least that of $Y$ therefore has probability $(1-5m(K))/20$. Ties are null by the continuous variables. The event is exactly the existence of the displayed parameters $q,r$ with $(1-q)X+qY=U$. Conditional on $Y,Z_1,Z_2,Z_3$ this parametrization is injective by affine independence and its Jacobian into $X$ is $6D/(1-q)^4$. Thus
\[
 (1-5m(K))/20=3\int_0^{1/2}(m(K)-\bar L_K(q))(1-q)^{-4}dq.
\]
Use $\int_0^{1/2}(1-q)^{-4}dq=7/3$. The second equality of (1) follows from the same change of variables: its range with $q$ in the indicated interval is precisely $(2T-Y)\setminus T$ up to boundary, and $T\subset K$.

Equivalently, $m(K)-L_K(q,r)$ is a normalized determinant-weighted volume of affine embeddings of the fixed bipyramid $\operatorname{conv}(\Delta,\lambda)$ into $K$, where the external point $\lambda$ has barycentric coordinates $(-q,r_1,r_2,r_3)/(1-q)$ in the reference tetrahedron. Indeed the four images of the vertices of $\Delta$ determine the affine map, and the extra condition is that the image of $\lambda$ lies in $K$. The orientation of this comparison is **into** $K$.

## 2. Sharp endpoint

For each two-dimensional facet $F$ write
\[
 m_2(F)=\frac{E|\operatorname{conv}(Z'_1,Z'_2,Z'_3)|}{|F|},\qquad
 \sigma_F(y)=\frac{|F|\operatorname{dist}(y,\operatorname{aff}F)}{3V},
 \qquad C(K)=\sum_F m_2(F)\,E_Y\sigma_F(Y)^4,
\]
with the $Z'_i$ independent and uniform on $F$; $|F|$ denotes ordinary area. There are at most countably many such facets, even for a nonpolyhedral body. The following limits hold:
\[
 \lim_{q\downarrow0}\frac{L_K(q,r)}{q^3}=\frac{9\,C(K)}{2r_1r_2r_3},
 \qquad
 \lim_{q\downarrow0}\frac{\bar L_K(q)}{q^3\log^2(1/q)}=27\,C(K).
 \tag{2}
\]
Moreover
\[
 C(K)\le\frac{1}{12}\cdot\frac4{35}=\frac1{105},
\]
with equality exactly for tetrahedra. Thus the sharp coefficient in the **averaged** endpoint is $9/35$. For each fixed body not affinely a tetrahedron this proves strict averaged loss comparison for all sufficiently small positive $q$, with a body-dependent threshold. The fixed-$r$ comparison has sharp coefficient $3/(70r_1r_2r_3)$ and analogous strictness. There is no uniform assertion as $K$ varies.

### 2a. The radial formulas

Condition on an interior $Y$ and write $Z_i=Y+t_i(B_i-Y)$, with independent $B_i$ on the boundary distributed according to cone probability from $Y$ and $t_i$ independent with densities $3t_i^2$ on $[0,1]$. This decomposition is ordinary radial integration. Set $d_B=|\operatorname{conv}(Y,B_1,B_2,B_3)|/V\le1$, and write $g_Y$ for the gauge of $K-Y$. Then $L_K$ is the expectation over $Y,B$ of
\[
 27d_B\int_{[0,1]^3}\prod t_i^3\ 
 \mathbf1\{g_Y(\sum r_i t_i(B_i-Y))>1-q\}\,dt. \tag{3}
\]
The triangle inequality makes $\sum r_i(1-t_i)<q$ necessary. If the three $B_i$ lie on one supporting plane, this condition is also sufficient because its normalized supporting functional gives equality in the triangle inequality. Otherwise
\[
 \delta=1-g_Y((B_1+B_2+B_3)/3-Y)>0:
\]
equality would give one supporting plane through all three. By first peeling off the minimum coefficient and then using subadditivity,
\[
 1-g_Y(\sum r_it_i(B_i-Y))\ge
 \sum r_i(1-t_i)+3\delta\min_i r_it_i. \tag{4}
\]
For fixed positive $r$ and fixed $\delta>0$, the indicator in (3) vanishes for all sufficiently small $q$, as it requires $r_i t_i>r_i-q$ for each $i$.

On the common-plane event the change of variables $u_i=r_i(1-t_i)/q$ in (3) yields for fixed $r$ an asymptotic integral $q^3/(6r_1r_2r_3)$ before the prefactor $27d_B$; it is always at most this. Dominated convergence applies. When $d_B>0$ a common supporting plane through the three points must contain a two-dimensional face. The probability that all $B_i$ lie in a given facet is $\sigma_F(Y)^3$ (pyramids from $Y$), and then the endpoints are independent uniform points of the facet. The conditional mean of $d_B$ is $\sigma_F(Y)m_2(F)$. Hence $E[d_B\mathbf1_{\rm common}]=C(K)$, proving the first limit.

### 2b. The logarithmic corners

We detail the angular average over $r$ because integrating the fixed-$r$ equivalent directly would diverge. Put $l=\log(1/q)$. The integral in (3) before its prefactor is bounded by
\[
 \prod_i\min(1,q/r_i).
\]
Its uniform $r$-average is $O(q^3(1+l)^2)$: partition by the largest coordinate, which is at least $1/3$, then integrate the two smaller coordinates independently up to $1$. If $\delta>0$ and (3) contributes, (4) forces some $r_i\le q(1+1/(3\delta))$. Restricting one small coordinate to this range improves the bound to $O_\delta(q^3(1+l))$. Thus after normalization and dominated convergence the non-common triples do not contribute.

On common-plane triples discard $\min_i r_i<q$ at cost $O(q^3(1+l))$ by the same bound. In the remaining region the change of variables from §2a gives
\[
 \frac{q^3}{r_1r_2r_3}\left(\frac16+O\Big(\sum_i q/r_i\Big)\right)
\]
uniformly, by bounding $1-\prod(1-qu_i/r_i)^3$ on the positive three-simplex. The integrated error is $O(q^3(1+l))$ by the largest-coordinate partition and $\int_q^1 q\,dr/r^2\le1$. Finally
\[
 2\int_{\min r_i\ge q}\frac{dr_1dr_2}{r_1r_2r_3}=6 l^2+O(1+l).
\]
For example on each region where a specified coordinate is largest, write the remaining two as $x,y$. Replacing $1/(1-x-y)$ there by $1$ costs $O(1+l)$ since the difference is bounded by $3(x+y)$. The region contains $[q,1/4]^2$ and is contained in $[q,1]^2$, proving the leading coefficient. Multiplying by the prefactor $27$ gives the second limit of (2).

### 2c. Sharp coefficient by a one-dimensional comparison

The classical planar Sylvester theorem gives $m_2(F)\le1/12$ with equality for triangles (see e.g. Ambrus–Böröczky, https://arxiv.org/pdf/1005.5024). Also $\sum_F\sigma_F(y)\le1$ for each interior $y$ by disjoint pyramid interiors. For every facet separately let $S(t)=\mathbb P(\sigma_F(Y)\ge t)$ up to the maximum height. Its cube root is concave by Brunn–Minkowski applied to the clipped bodies. It starts at $1$ with derivative $-1$: $S'(0+)=-3$ by area of $F$ and the chosen distance scaling, with the adjacent section areas tending to $|F|$ by convexity and compactness. Thus $S(t)\le(1-t)_+^3$. In particular $w=4E\sigma_F\le1$.

For completeness, the special Berwald inequality $E\sigma_F^4\le w^4/35$ also follows directly. Concavity places $S^{1/3}$ above the chord to zero, so $\max \sigma_F\le4E\sigma_F=w$. Compare $S$ to $(1-t/w)_+^3$: both integrals are $w/4$, and because $S^{1/3}$ is concave starting at one, their difference can only change sign from positive to negative. Weight by $4t^3$ to get the asserted fourth moment. Consequently
\[
 C(K)\le\frac1{420}\sum_F w_F^4\le\frac1{420}\sum_F w_F\le\frac1{105}.
\]
Equality requires four facets with $w_F=1$ and no other positive-area facets. In fact even a single $w_F=1$ gives $\max\sigma_F=1$ by equality in the tangent-line integral for $S$; $K$ contains, and has the same volume as, a pyramid with base $F$. Equality for the planar factor forces $F$ triangular, hence a tetrahedron. Conversely tetrahedra achieve all these equalities.
