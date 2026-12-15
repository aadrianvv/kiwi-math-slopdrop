# Sharp rates for small cells: the one-cut formula

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. Scope and results

Use the typical-cell model of [the main proof](PROOF.md) in
dimension $d\ge2$, now with even probability law
$\varphi(du)=f(u)\,\sigma(du)$, where $\sigma$ is **unnormalized**
surface area on $S^{d-1}$. Assume
$$
                   f\in L^{d/(d-1)}(\sigma).                         \tag{1}
$$
We write $N(K)$ for the number of facets to distinguish it from the
density. The typical cell $Z$ is centered at its unique incenter.
As in [Bonnet's Example 2](https://arxiv.org/pdf/1702.01964#page=4)
and [Theorem 4.3](https://arxiv.org/pdf/1702.01964#page=18),
the problem is to measure the failure of the small-cell simplex
limit. That theorem gives bounds of order $\gamma a$ below and
$\gamma a\log(1/(\gamma a))$ above under **bounded density**, with
the upper order conjectured sharp for inradius. The main proof
already supplies this lower bound for inradius. Here we obtain its
constant, extend the density range, and give an equivalent for
every increasing homogeneous size.

Take $U=(u_0,\ldots,u_d)$ with the probability law proportional to
$\Delta_d(U)\,\varphi^{d+1}(dU)$ restricted to tuples positively
spanning $\mathbb R^d$. Here $\Delta_j$ denotes $j$-dimensional simplex
volume. This is (2) in the main proof, with the normalizing integral
denoted by $D$. Set
$$
 T=\{x:\langle u_i,x\rangle\le1\text{ for all }i\},\qquad
 X=\Phi(T)=\int h_T(u)\,\varphi(du),\qquad v=\gamma a.
$$
The simplex $T$ has inradius one. Define, for $n\in S^{d-1}$,
$$
 \begin{aligned}
 \psi(n)&=\int\langle u,n\rangle_+\,\varphi(du),\\
 A(n)&=\int_{\left(S^{d-1}\cap n^\perp\right)^d}
    \mathbf1_{\{w_1,\ldots,w_d\ \mathrm{positively\ span}\ n^\perp\}}
    \Delta_{d-1}(w)^2 \prod_{i=1}^d f(w_i)\,\sigma_n(dw_i),\\
 C_\varphi&=\frac{(d+1)(d-1)!}{dD}
              \int \psi(n)^2 A(n)\,\sigma(dn),
 \end{aligned}                                                       \tag{2}
$$
with $\sigma_n$ ordinary equatorial area (counting measure on $S^0$).
The sections are interpreted almost everywhere.

**Theorem 2.** We have $0<C_\varphi<\infty$ and
$$
 \Pr(X>x)\sim C_\varphi/x,\qquad
 \Pr(N(Z)>d+1\mid r(Z)<a)\sim
               \tfrac12 C_\varphi\,v\log(1/v).                      \tag{3}
$$
The exponent in (1) is sharp for an $L^p$ assumption guaranteeing
this order: for every $1\le p<d/(d-1)$ there are $L^p$ probability
densities with strictly larger order than $v\log(1/v)$.

**Theorem 3.** Let $S$ be a continuous, increasing under inclusion,
degree-one homogeneous size, normalized by $S(B)=1$ for the unit ball.
For a degree-$k$ functional $\Sigma$ with $\Sigma(B)>0$, one can use
$S=(\Sigma/\Sigma(B))^{1/k}$. The shapes below all use incenter zero;
translation invariance of $S$ is not otherwise needed. Write
$$
 \begin{aligned}
 T_{u,s}&=T\cap\{x:\langle u,x\rangle\le s\},\\
 H_S(T)&=\int\varphi(du)\int_1^{h_T(u)} S(T_{u,s})^{-2}\,ds,\\
 L_S(y)&=\mathbb E[H_S(T)\mathbf1_{\{X\le y\}}].
 \end{aligned}
$$
Then
$$
 \boxed{\quad
 \Pr(N(Z)>d+1\mid S(Z)<a)
       \sim\frac{v\,L_S(1/v)}{2\mathbb E[S(T)^{-1}]}\quad}            \tag{4}
$$
as $v\downarrow0$. The factor $L_S$ is slowly varying, possibly
converging to a positive finite number. Conditionally on a small
nonsimplex, the number of facets is $d+2$ with probability tending
to one. Section 5 gives examples, including the whole range of
logarithmic exponents between the two orders in Bonnet's theorem.

## 2. The tail integral for continuous angular weights

In this section use continuous bounded angular weights in the
integral for $\Pr(X>x)$; we will extend to (1) in §3. The content
$\Phi$ itself may use the original law throughout, even when the
weights in the tuple integral are approximated.

On a positively spanning tuple let $x_i$ denote the vertex of $T$
opposite $u_i$. Split by a farthest vertex, breaking ties by index.
For the term with $x_0$ farthest write
$$
     u_i=s n+\sqrt{1-s^2}\,w_i,\quad
     w_i\in S^{d-1}\cap n^\perp,\quad 1\le i\le d.
$$
Here $n$ is a unit normal to the affine hull of $u_1,\ldots,u_d$
chosen for positive offset $0<s<1$. Null exceptional tuples can be
discarded. Then $x_0=n/s$, so $X>x$ requires $s<1/x$. The change
of variables is
$$
 \prod_{i=1}^d\sigma(du_i)
    =(d-1)!\Delta_{d-1}(w)(1-s^2)^{(d^2-2d-1)/2}
        \,ds\,\sigma(dn)\prod_{i=1}^d\sigma_n(dw_i).                 \tag{5}
$$
This is the spherical slicing used also in Bonnet's Lemma 4.2.
For the factor, put $q=\sqrt{1-s^2}$. Varying the $w_i$ in their
equators gives $q^{d(d-2)}$. In the remaining unit tangent directions
$q n-s w_i$ at $u_i$, the differentials are
$ds/q-\langle w_i,dn\rangle$, with absolute determinant
$(d-1)!\Delta_{d-1}(w)/q$. The positive offset fixes the sign of
$n$, so there is no factor two. Coincident transverse points in
$d=2$ have zero Jacobian and can be omitted.

Scale $s=z/x$, $0<z<1$. Apart from null sets or zero Jacobian, the
spanning test tends to the requirement that the $w_i$ positively
span $n^\perp$ and $\langle u_0,n\rangle<0$. Indeed the coefficient
of $u_0$ needed to put zero in the convex hull is
$s/(s-\langle u_0,n\rangle)$ when $\langle u_0,n\rangle<0$, and
then the transverse target tends to zero. Almost surely no $d-1$
of the transverse vectors are linearly dependent, and the zero
projection case for $u_0$ is null. In the positive case the other
vertices stay bounded, since their defining normals have independent
limits. Therefore $x_0$ is eventually the unique farthest,
$sT\to[0,n]$, and
$$
 sX\longrightarrow\psi(n),\qquad
 \Delta_d(U)\longrightarrow
         |\langle u_0,n\rangle|\,\Delta_{d-1}(w)/d .
$$
The indicator of $X>x$ tends to $\mathbf1_{\{z<\psi(n)\}}$ except
on a null graph. All weights after multiplying the integral by $x$
are dominated on this range for $x\ge2$, so dominated convergence
applies. The $z$ integration gives $\psi(n)$ and the $u_0$ integration
gives another $\psi(n)$ by evenness when the angular weights are
$f$. Summing the $d+1$ identical limits and normalizing gives (2).
If the tuple weights are instead a continuous even approximation
$f_j$, the first factor remains $\psi(n)$ and the second uses
$f_j\,d\sigma$; $A(n)$ then uses $f_j$ as well.

## 3. Uniform control at the density endpoint

Let $\mathcal Rg(n)=\int g(w)\,\sigma_n(dw)$ be equatorial integration.
For $p_*=d/(d-1)$ one has
$$
              \|\mathcal Rg\|_{d}\le C_d\|g\|_{p_*}.                \tag{6}
$$
Indeed for positive continuous $g$ take the star body with radial
function $g^{1/(d-1)}$. Its section volumes are
$\mathcal Rg/(d-1)$ and its volume is $\int g^{p_*}\,d\sigma/d$.
The [Busemann intersection inequality for star bodies](https://arxiv.org/pdf/2208.03882#page=1)
gives (6) by polar integration. One may first take the even part,
since equatorial integration is unchanged. The case $d=2$ also
follows directly. Density and Fubini on incident equators extend
the bound and identify the operator almost everywhere for measurable
weights.

The same bound holds uniformly for the normalized belt averages
$$
 \mathcal B_tg(n)=\frac1t\int_{|\langle u,n\rangle|\le t}
                              g(u)\,\sigma(du),\qquad 0<t<1/8 .
$$
For nonnegative $g$, let $\mathcal A_{4t}$ be the normalized
geodesic cap average of radius $4t$, an $L^{p_*}$ contraction by
Jensen and rotation invariance. Every point of the belt lies within
$2t$ of the equator and hence its $4t$ cap meets the equator in
measure at least $c_dt^{d-2}$. By Fubini and the cap volume bound,
$\mathcal B_t g\le C_d\mathcal R(\mathcal A_{4t}g)$.

It follows that for $d$ vectors with arbitrary nonnegative weights
$g_i$, the product integral over tuples that lie within one common
belt of width $t$ is at most
$$
                        C_dt\prod_i\|g_i\|_{p_*}.                    \tag{7}
$$
In fact, if one normal works, all normals within distance $t$ of it
work at width $2t$. Their area is at least $c_dt^{d-1}$. Integrate
the product of the $d$ unnormalized wider belt masses over normals,
use Hölder and the preceding bound, then divide by this area. Here
we only need $t<1/16$.

Approximate $f$ by nonnegative continuous even probability densities
$f_j$ in $L^{p_*}$. In each farthest-vertex term of §2, keep $X$
computed with the original $\varphi$. The $d$ defining normals of
that vertex lie in a common belt of width $1/x$. Since $\Delta_d$
is bounded, telescoping the product of densities, using (7) on those
$d$ normals and $L^1$ on the remaining one, bounds the change in
the **unnormalized** tail multiplied by $x$ by
$O(\|f_j-f\|_{p_*})$ uniformly for $x>16$. The limit integral
converges too, by telescoping, (6) and Hölder for the transverse
factors and uniform convergence for the $u_0$ factor. Normalization
by the original $D>0$ proves the first assertion of (3).

The constant is finite by (6). It is positive: $\psi$ has positive
minimum, and $\mathcal R f>0$ on a set of normals of positive area
by Fubini. On almost every such equator $d$ independent draws from
the normalized even section have every $d-1$ linearly independent,
and an independent sign choice gives positive spanning with positive
probability. The same assertion on $S^0$ uses the opposite signs.
Thus $A(n)>0$ on a positive-measure set.

For sharpness below $p_*$, fix $e\in S^{d-1}$ and take
$f(u)$ proportional to $|\langle e,u\rangle|^{-\beta}$ with
$1-1/d<\beta<1/p$. This is an even $L^p$ probability density after
normalization. For small $t>0$ require $u_i$, $1\le i\le d$, to have
heights in $[t,2t]$ above $e^\perp$, with normalized transverse
projections in fixed small neighborhoods of the vertices of a
regular simplex around zero there. Require
$\langle u_0,e\rangle<-1/2$. Then $\Delta_d$ is bounded below,
and the tuple positively spans: the transverse-simplex coefficients
remain positive by continuity and the coefficient of $u_0$ is
positive by the height equation. The simplex $T$ contains $e/(2t)$,
so $X\ge c/t$. The tilted probability of this event is at least
$c' t^{d(1-\beta)}$ by spherical coordinates. By (7) of the main
proof the inradius failure probability is therefore at least
$c'' v^{d(1-\beta)}$, strictly larger in order than $v\log(1/v)$.
This distinguishes the general absolute-continuity wording of
Example 2 from the bounded-density hypothesis in Theorem 4.3.

## 4. The one-cut law

The rest needs only $\Pr(X>x)\sim C_\varphi/x$. In (3) of the
main proof write $r=az$. Conditional on $T,z$, in the rescaled
cell $Z_r/r$ the extra planes that cut $T$ are a Poisson process
with intensity
$$
             vz\,\varphi(du)\,ds,\qquad 1<s<h_T(u).
$$
Their mean count is $vz(X-1)$. Every resulting body still contains
$B$, so small size requires $0<z<1$. The radius density in $z$ is
$v e^{-vz}$. For each fixed $T$ the chance of any cut tends to
zero. Dominated convergence therefore gives
$$
                \Pr(S(Z)<a)\sim v\,\mathbb E[S(T)^{-1}].
$$
Exactly one cut, together with small size, has probability
$$
 v^2\,\mathbb E\int\varphi(du)\int_1^{h_T(u)}ds
              \int_0^{1/S(T_{u,s})} z e^{-vzX}\,dz .                 \tag{8}
$$
This counts planes cutting the **original** simplex, even if a
later cut would have rendered some plane redundant. A nonsimplex
requires at least one and follows from at least one such cut:
all original tangencies survive and the simplex is strictly reduced.
Exactly one gives exactly one extra facet.

We have $0<H_S\le X-1$ almost surely since $\varphi$ has a density
and $h_T=1$ only at the finitely many tangent normals. If
$\mathbb E H_S<\infty$, (8) divided by $v^2$ tends to
$\mathbb E H_S/2$ by domination. Otherwise restrict first to
$X\le1/v$. The contribution to (8) from the remaining tail is
$O(v^2)$ since its probability is at most $v\Pr(X>1/v)$.
On the restricted range omission of the exponential costs at most
$$
 O\big(v^3\mathbb E[X^2;X\le1/v]\big)=O(v^2).
$$
Consequently (8) is asymptotic to $v^2L_S(1/v)/2$ in both cases.
Also $L_S(cy)-L_S(y)=O_c(1)$ for each fixed $c>1$ by the tail
bound, proving slow variation when divergent and trivially when
convergent.

The probability of small size with two or more potential cuts is
at most
$$
             v\mathbb E\min(1,v^2X^2)=O(v^2).
$$
This suffices when $L_S$ diverges. For integrable $H_S$ we need
$o(v^2)$. Fix $0<\delta<1<K$. The ranges $X\le\delta/v$ and
$X>K/v$ cost at most $O((\delta+1/K)v^2)$ together. On the middle
range the events $z<\eta$ or a potential cut at support $s<\eta/v$
cost $O(\eta v^2/\delta)$, since the mean number of such low cuts
given $T,z\le1$ is at most $\eta$ and
$\Pr(X>\delta/v)=O(v/\delta)$.

Otherwise $z\ge\eta$ and every cut retains $\alpha T$ for a fixed
$\alpha>0$ depending on $\eta,K,\varphi$: the radius
$\max_{x\in T}\|x\|$ is at most $X/\min\psi$. Small size then
requires $S(T)\le1/(\eta\alpha)$. But for each fixed $M$,
$$
 \mathbb E[X-1; S(T)\le M]\le M^2\mathbb E H_S<\infty
$$
by inclusion monotonicity. Thus
$\Pr(X>\delta/v,\ S(T)\le M)=o(v)$, costing $o(v^2)$ after the
radius integral. Let $v\downarrow0$, then $\eta\downarrow0$, then
$\delta\downarrow0$ and $K\uparrow\infty$. This proves the required
negligibility and hence (4) and the conditional facet assertion.

For inradius $H_r=X-1$ and $r(T)=1$, so
$L_r(y)\sim C_\varphi\log y$ by the tail equivalent.
This proves the second part of (3).

## 5. Examples and checks

For uniform directions in the plane, $\psi=1/\pi$ and $A=2/\pi^2$
by the two ordered opposite choices on $S^0$. Also $D=3/(4\pi)$:
the sum of the three absolute two-vector determinants has expectation
$6/\pi$; positive spanning under independent signs has probability
$1/4$, and the triangle area under those signs is half that sum.
Thus $C_\varphi=8/\pi^2$ and the coefficient in the conditional
inradius equivalent is $4/\pi^2$ in the stated $\gamma$ convention.

For $S=(V_j/V_j(B))^{1/j}$ with $V_j$ the $j$-th intrinsic volume,
$1\le j\le d$, the factor $L_S$ has a finite limit. For a cut
at level $s\in[1,h_T(u)]$ the body retains $B$ and a segment from
zero of length $s$ in a farthest-vertex direction. Their convex hull
contains a $j$-dimensional cone of height $s$ with unit
$(j-1)$-ball base (a segment for $j=1$). Hence $V_j\ge c_js$.
The resulting bound $H_S(T)\le C\int_1^{X/\min\psi}s^{-2/j}\,ds$
is integrable. Thus the conditional probability is asymptotic to
a positive constant times $v$ even for volume-normalized size.

For $0\le\alpha\le1$ consider
$$
           S_\alpha(K)=r(K)\,[1+\log(R(K)/r(K))]^\alpha ,
$$
where $R$ is circumradius. This size is increasing in both radii
on $0<r\le R$, continuous and homogeneous. As $X\to\infty$,
$$
 H_{S_\alpha}(T)\sim X/(\log X)^{2\alpha}.
$$
Indeed on the portion with $s\ge X/(\log X)^4$ the cut body's
inradius is one and its circumradius lies between $s/2$ and
$X/\min\psi$, by the same segment argument. The complement has
measure at most $X/(\log X)^4$, and the total measure is $X-1$.
Integrating against the tail in (3), or using partial integration,
gives
$$
 L_{S_\alpha}(y)\sim
 \begin{cases}
  C_\varphi(\log y)^{1-2\alpha}/(1-2\alpha),&0\le\alpha<1/2,\\
  C_\varphi\log\log y,&\alpha=1/2,\\
  \mathbb E H_{S_\alpha}(T),&1/2<\alpha\le1 .
 \end{cases}
$$
In particular neither endpoint order alone describes the whole
class of sizes.
