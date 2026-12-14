# The covering-radius bound for simplices with collinear interior points

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r236.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

**Theorem.** Suppose a lattice simplex $P$ of dimension $d\ge1$
contains $k\ge2$ distinct collinear interior lattice points. Then

$$
\boxed{\displaystyle \mu(P)\le\frac{d-1}{2}+\frac1{k+1}.} \tag{1}
$$

The bound is sharp for every $d,k$ in this range. We give an exact
finite test for equality. In particular (1) proves the numerical part
of Conjecture D of [Codenotti, Santos and Schymura](https://arxiv.org/pdf/1903.02866#page=5)
for **all lattice simplices with two interior lattice points in every
dimension**. For larger $k$ it applies in particular if all $k$
interior lattice points are collinear. It does not settle the numerical
conjecture for arbitrary polytopes or for arbitrary noncollinear
interior sets. The paper already establishes the planar bound.

A [companion example](PROJECTION.md) disproves the separate weighted
projection conjecture (CSS Conjecture 5.3). We make no new claim for
the non-hollow bound alone, the discrete surface inequality, the
unweighted covering minima, or the counterexamples to the proposed
equality lists. See the [source comparison](../../../review/reports/r236.md)
for earlier work.

We identify the lattice with $\mathbb Z^d$ in lattice coordinates,
writing $\mu(P)=\inf\{t\ge0:tP+\mathbb Z^d=\mathbb R^d\}$.
Translation of the body does not change coverage at any given scale.
In particular the covering scales form an upper interval, by translating
the body to contain zero.

## 1. Projection and chords

We give details of the non-hollow covering bound used below.
The unweighted estimate is prior work, not a novelty claim. See
[Dong, Paper 26, Corollary 3](https://github.com/Horace-Maxwell/ai4math-results/blob/28c2d85b6dab86446caba8d0403535946d9ce129/papers/css-covering-minima/note.tex),
[Fang, Corollary 2](https://zenodo.org/records/24520635) and
[the formal proof of Conjecture A's inequality](https://github.com/lefttosolve2/open-math-agents/pull/128946).

If $U$ is a rational subspace, $\pi$ the quotient by $U$, and
$P$ contains a translate of a body $K\subset U$, then

$$
\mu(P)\le\mu(\pi P)+\mu_U(K), \tag{2}
$$

using respectively the projected lattice and the lattice in $U$.
Indeed translate $P$ so it contains $K$. At any scale $a>\mu(\pi P)$
an arbitrary target can be brought, by subtracting an ambient lattice
vector and a point of $aP$, into $U$. The remaining vector is covered
by $bK$ modulo the lattice in $U$ for $b>\mu_U(K)$, and
$aP+bK\subseteq(a+b)P$. Take infima.

Every $n$-dimensional lattice polytope $Q$ containing an interior
lattice point has $\mu(Q)\le n/2$. In dimension zero use radius zero.
Otherwise translate that point to the origin and take an
inclusion-minimal subset of the vertices with zero in its convex hull.
It forms a simplex $R$ with zero in its relative interior: dependence
of the affine coordinates would allow perturbation until a coefficient
vanishes. Its span has dimension $a\ge1$ and is rational. The
projection of $Q$ along this span still has an interior lattice point.
By induction and (2) it suffices to prove $\mu(R)\le a/2$ in its span.

Write $w_0,\ldots,w_a$ for the vertices of $R$ and choose positive
integers $m_i$ with $\sum_i m_iw_i=0$ by rational barycentric
coordinates. For a target $\sum_i c_iw_i$, the fractional coefficients
$\{c_i+t m_i\}$ represent it modulo the lattice. Their sum $f(t)$
has mean $(a+1)/2$ on the unit circle, and modulo one it is uniform
because $\sum_i m_i\ne0$. Any such function has infimum at most
its mean minus $1/2$: for $L=\inf f$ it dominates the representative
of its residue in $[L,L+1)$, of mean $L+1/2$. This gives the desired
bound since $0\in R$.

Now suppose the interior points lie along a primitive lattice vector
$u$. Let

$$
w=\max\{t\ge0:tu\in P-P\}
$$

be the maximum chord length parallel to $u$ in lattice units.
The projection along $u$ has an interior lattice point, and a chord of
length $w$ in this direction has one-dimensional covering radius
$1/w$. Thus, even for nonsimplicial lattice polytopes,

$$
\mu(P)\le\frac{d-1}{2}+\frac1w. \tag{3}
$$

## 2. A finite mean for a simplex

For another finite computation of a simplex covering radius using
Cayley digraphs, compare [CSS, Appendix B](https://arxiv.org/pdf/1903.02866#page=33).
Here the key is a mean bound on a group in homogenized coordinates,
which will be compared with the longest chord.

Let $v_0,\ldots,v_d$ be the vertices and $b_i=(v_i,1)$. Write
$\mathbb T=\mathbb R/\mathbb Z$ and put

$$
G=\left\{g\in\mathbb T^{d+1}:\ \sum_i g_i b_i=0
                      \ \text{in }\mathbb T^{d+1}\right\}.
$$

This group is finite since the $b_i$ are independent. If the image in
coordinate $i$ has order $q_i$, set

$$
z_i=1/q_i,\qquad S=\sum_i z_i,\qquad
Y=\prod_i (z_i\mathbb Z/\mathbb Z).
$$

For real phases $c=(c_i)$ define
$h(c)=\min_{g\in G}\sum_i\{c_i+g_i\}$ with fractional parts in
$[0,1)$. We have

$$
\mu(P)=\sup_c h(c)-1=S-1+\max_{y\in Y} h(y). \tag{4}
$$

For the first equality, whenever $0\le t<\mu(P)$ choose a target $x$
not covered at scale $t$ and solve $\sum c_i b_i=(x,t)$. Every
fractional coefficient vector in the minimum gives a lattice translate
of $x$ in its first coordinates, with coefficient sum congruent to
$t$ modulo one. If its sum were at most $t$, adding a nonnegative
integer to one coefficient would give coverage at scale $t$. Thus
$h(c)\ge t+1$.

Conversely, for $h(c)>1$ use the target given by the first coordinates
of $\sum_i c_i b_i$ and put $t=h(c)-1$. Coverage at this scale would
give nonnegative coefficients summing to $t$ and differing from $c$
by a vector reducing to $G$ modulo one, contradicting $h(c)>t$ after
taking fractional parts. Hence $\mu(P)\ge h(c)-1$; the claim is
automatic when $h(c)\le1$. For the second equality in (4), write
$c_i=y_i+\epsilon_i$ modulo one with $y\in Y$ and
$0\le\epsilon_i<z_i$. Then $h(c)=h(y)+\sum_i\epsilon_i$, and these
increments can approach their upper endpoints simultaneously.

For each $y\in Y$ the mean of $\sum_i\{y_i+g_i\}$ over uniform
$g\in G$ is $\sum_i(1-z_i)/2$, by uniformity in each coordinate.
Consequently

$$
\mu(P)\le\frac{d-1}{2}+\frac S2. \tag{5}
$$

Equality in (5) holds exactly when some $y\in Y$ makes
$\sum_i\{y_i+g_i\}$ constant over $g\in G$, since a minimum equals a
finite mean only for a constant list.

## 3. Combining the bounds

For the given direction $u$ write $(u,0)=\sum_i\delta_i b_i$, so
$\sum_i\delta_i=0$. In barycentric coordinates the chord length satisfies

$$
\frac1w=\sum_i(\delta_i)_+=\frac12\sum_i|\delta_i|. \tag{6}
$$

Indeed, a difference of two probability vectors has positive part of
mass at most one. Conversely the positive and negative parts of
$\delta$, each divided by their common mass, are probability vectors
realizing the corresponding chord.

Choose the two extreme points among our $k$ interior lattice points,
say $p$ and $p+Lu$ with integer $L\ge k-1$. Their barycentric vectors
$\lambda$ and $\lambda+L\delta$ have all coordinates positive and
reduce into $G$ modulo one. In particular their $i$th coordinates are
at least $z_i$. Therefore

$$
S\le\sum_i\min(\lambda_i,\lambda_i+L\delta_i)
=1-\frac Lw\le1-\frac{k-1}{w}. \tag{7}
$$

If $w\ge k+1$, (3) proves (1); otherwise (7) gives $S<2/(k+1)$
and (5) proves (1) strictly.

**Equality test.** Equality in (1) is equivalent to all three conditions:

1. $w=k+1$;
2. $S=2/(k+1)$;
3. some $y\in Y$ gives constant height $\sum_i\{y_i+g_i\}$ on $G$.

Necessity follows from (3), (5), (7) and the equality condition in
(5), while sufficiency follows from (4) and the finite mean. This
criterion is intrinsic and finite, not an assertion of a particular
unimodular normal form.

## 4. Sharpness

Put $K=k+1$ and take $Q\subset\mathbb R^{d-1}$ with vertices
$e_1,\ldots,e_{d-1},-\mathbf1$, using a single point for $d=1$.
Consider the simplex with base $(Q,0)$ and apex $(0,K)$.
Order its $d$ base vertices first. Its group $G$ consists of

$$
\left(\frac{a}{dK},\ldots,\frac{a}{dK},-\frac aK\right)\pmod1,
\qquad 0\le a<dK,\quad a\in\mathbb Z.
$$

Indeed the horizontal rows force all base residues equal, and the
last spatial row and the height row give the remaining constraints.
Interior lattice points must have all barycentric coefficients strictly
between zero and one and summing to one. The base coefficients are
equal, so these points are precisely $(0,j)$ for $1\le j<K$.

Here $w=K$ in the vertical direction and
$S=d/(dK)+1/K=2/K$. Choose base phases $j/d$ for
$j=0,\ldots,d-1$, and apex phase $1-1/K$. These belong to $Y$.
The sum of the base fractional parts is $(d-1)/2+\{a/K\}$ by
uniform spacing, and the apex contributes $1-1/K-\{a/K\}$.
The total is constant. Thus equality holds for all $d,k$, as claimed.
