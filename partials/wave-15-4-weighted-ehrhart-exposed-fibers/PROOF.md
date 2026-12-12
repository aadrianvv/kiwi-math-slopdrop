> **ID:** `Wave 15.4` · **Category:** Partial Theorem
> **Field:** Discrete geometry and tilings · **Source Year:** 2024
> **Target / Source:** [Self-posed](https://doi.org/10.1007/s00026-026-00822-0)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_weighted_ehrhart_polygons.py`](checks/replay_weighted_ehrhart_polygons.py), [`checks/scan_weighted_ehrhart_polygons.py`](checks/scan_weighted_ehrhart_polygons.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-15-4.md)

---

# Exposed weight fibers: positivity is equivalent to being a join

Source: *Ehrhart functions of weighted lattice points*, Annals of
Combinatorics (2026), Definition 1.4, Theorem 2.4, §6.
https://doi.org/10.1007/s00026-026-00822-0

(J. A. De Loera, C. E. Valencia, R. H. Villarreal, C. Wang; arXiv:2412.17679,
published in Ann. Comb. on 5 May 2026. Their §6 asks for "a sufficient and
necessary condition" for positivity of the numerator of the q-weighted
Ehrhart series, beyond the sufficient condition of Theorem 2.4, and
"perhaps … a classification of those polytopes that have compatible
triangulations"; their Example 2.5 shows that compatibility is not
necessary in general.)

**Scope.** Exact answer to both geometric questions in §6 on the
substantial subclass in which every vertex of the input polytope maps
to a vertex of the weight image. No assumption of affine independence
of the weight vectors. The appendix also classifies all lattice polygons.

Let $`P`$ be a lattice polytope, $`d=\dim P`$, and $`w`$ an integral
linear map. Suppose the distinct weights $`b_1,\ldots,b_s`$ of vertices
of $`P`$ are all exposed vertices of $`w(P)`$. Set
$`P_i=P\cap w^{-1}(b_i)`$ and $`d_i=\dim P_i`$.
Write

```math
F(q,x)=\sum_{n\ge0}\sum_{a\in nP\cap\mathbb Z^m}q^{w(a)}x^n.
```

Then its reduced denominator, normalized to constant term 1 in $`x`$,
is exactly

```math
D(q,x)=\prod_{i=1}^{s}(1-q^{b_i}x)^{d_i+1}.
```

In addition the following are equivalent:
1. The reduced numerator has all coefficients nonnegative.
2. There is a lattice triangulation whose maximal simplices have the
   same multiset of weight vectors.
3. $`P`$ is the geometric join of the fibers $`P_i`$; equivalently
   $`\sum_i(d_i+1)=d+1`$.
In this case the multiset has $`d_i+1`$ copies of each $`b_i`$.

**Denominator upper bound.** Triangulate $`P`$ using only its vertices
and choose a generic point in the interior of its cone to decompose
that cone as half-open simplicial cones. In each summand the primitive
rays have last coordinate 1, so a fundamental parallelepiped gives
the corresponding denominator as the product of $`1-q^{w(v)}x`$
over simplex vertices $`v`$. No simplex has more than $`d_i+1`$
vertices in $`P_i`$ since they are affinely independent. Thus the
displayed product is a common denominator; its numerator is a
polynomial in $`x`$ with Laurent-polynomial coefficients in $`q`$.

**No cancellation.** Fix $`i`$. Choose a real vector $`c`$ strictly
exposing $`b_i`$, and specialize $`q_j=e^{c_j}`$. Then $`x_0=q^{-b_i}`$
is positive and smaller than each $`q^{-b_j}`$ for $`j\ne i`$.
The positive term series converges for $`0<x<x_0`$: all weights
of points in $`nP`$ satisfy $`q^{w(a)}\le q^{n b_i}`$ and there
are only polynomially many points at each grade. Keeping only the
points on the face $`nP_i`$ bounds the series below by the ordinary
Ehrhart series of $`P_i`$ at $`x/x_0`$. The latter diverges at order
$`d_i+1`$ with a positive leading constant, so a pole of that exact
order is necessary. A formal cancellation would have lowered the
exponent before specialization as well; division by the factor
$`1-q^{b_i}x`$ can be carried out in the Laurent coefficient ring
because its leading coefficient is a unit. Thus a specialization
cannot introduce missing factors, and all factors survive.

**Consequences for the numerator.** The homogenized spans of the
fibers have dimensions $`d_i+1`$ and together span the homogenization
of $`P`$. Thus $`D_0=\sum_i(d_i+1)\ge d+1`$, with equality if and
only if these spaces form a direct sum. Equality is exactly the
join condition. At $`q=1`$ the numerator is
$`(1-x)^{D_0-d-1}h_P^*(x)`$. If $`D_0>d+1`$ this numerator
vanishes at $`x=1`$; a nonzero Laurent polynomial with nonnegative
coefficients could not vanish when all variables are 1. The
numerator is nonzero (its constant coefficient in $`x`$ is 1).
Therefore positivity forces the join condition.

**Triangulations.** In a compatible triangulation all maximal
simplices have a common multiplicity $`m_i`$ of each exposed weight.
Every original polytope vertex appears in every triangulation's
vertex set, so all these weights are in the common support;
there might initially be other support weights. Each fiber is an exposed face; restriction
of the triangulation to it includes some $`d_i`$-simplex. Therefore
$`m_i\ge d_i+1`$. Counting vertices gives $`d+1\ge D_0`$, hence
equality and a join. Conversely on a join, choose any vertex
triangulations of the $`P_i`$, and join their simplices across all
fibers. The direct sum of homogenized spans gives uniqueness of
the decomposition into weighted points in the fibers, implying
that the joined simplices cover $`P`$ and meet along common faces.
This triangulation is compatible, and its half-open cone sum has
nonnegative numerators with the same denominator in every summand.
By the no-cancellation argument this is the reduced numerator.

**Examples.** For the square with $`w`$ the identity, the four
weight vectors are exposed but affinely dependent; each has fiber
dimension zero, and $`4>3`$, so positivity and compatibility both
fail. For any lattice tetrahedron with its vertices projected to
the four corners of a square, the weight vectors are again
affinely dependent, but the fibers are four points in a join and
the numerator is nonnegative.

**Prior work.** The source proves compatibility is sufficient in
general and explicitly shows it is not necessary without a
restriction. The additional claims here are exact pole multiplicities
and the converse on the exposed-weight domain. Targeted searches for
compatible triangulations, exact denominators, exposed weights, and
Cayley polytopes did not locate this formulation; priority is
provisional. The source also asks about half-open reciprocity:
do not count the standard weighted consequence of the known
Stanley/Miller–Reiner relative-cone reciprocity theorem separately.

## All lattice polygons, including internal vertex weights

For a polygon $`P`$ and a rank-one weight on its affine span, every
distinct weight $`b`$ of an original vertex contributes one factor
$`1-q^bx`$, except an extreme fiber that is an edge contributes
two. These are all the reduced denominator factors. In particular
the numerator is nonnegative exactly when the polygon is a triangle,
or a quadrilateral whose two nonextreme vertices have the same weight
and whose extreme fibers are two vertices. These are precisely the
compatible polygons. For multivariate weight of rank one use the
order along the image line. Rank zero is trivial and rank two makes
every original vertex exposed, so the first theorem applies to rank
two (positivity iff a triangle).

**Continuous pole test.** Normalize measure by the lattice in the
linear span of the homogenized cone $`C=\mathrm{cone}(P\times \{1\})`$, and first consider a scalar integral weight. For sufficiently
large real $`z`$, the lattice Riemann sum gives

```math
\lim_{\epsilon\downarrow0}\epsilon^{d+1}
F(e^{-\epsilon},e^{-z\epsilon})
=\int_C e^{-w(a)-zn}\,d(a,n).
```

Bounded truncations converge since the cone boundary has measure
zero; exponential decay in height controls the truncation error with
a uniform lattice count bound of order $`(1+n)^d`$ at height $`n`$.
Write the reduced denominator as
$`\prod_b(1-q^b x)^{e_b}`$ with $`E=\sum_b e_b`$.
Substitution gives
$`\epsilon^E(\prod_b(z+b)^{e_b}+O(\epsilon))`$.
The numerator is a finite Laurent polynomial; after substitution
its Taylor coefficients in $`\epsilon`$ are polynomials in $`z`$.
The first nonzero coefficient polynomial must be at degree
$`E-d-1`$, since for generic large $`z`$ the scaled series has a
finite strictly positive limit. Consequently the Laplace transform
on the right is rational with denominator dividing
$`\prod_b(z+b)^{e_b}`$. Its actual pole multiplicities are lower
bounds for the discrete ones.

**Polygons.** In affine coordinates with $`t=w`$, let $`l(t)`$ be
the length of the section of $`P`$ at $`t`$, extended by zero
outside the weight interval. Up to a positive constant the cone
Laplace integral is $`2\int l(t)/(z+t)^3\,dt`$, by height scaling
$`n^2`$. The left boundary of the polygon is convex piecewise
affine and the right boundary is concave piecewise affine.
At every internal height of a vertex, at least one slope changes
strictly; the change in $`l'`$ is always strictly negative.
Indeed a true polygon vertex off the extreme fibers is a genuine
corner of exactly one of these graphs. By integration by parts
on finitely many linear pieces, equivalently by pairing $`l''`$
with $`1/(z+t)`$, each internal vertex height is therefore a
nonzero simple pole. An endpoint gives a double pole iff its fiber
has positive length (the jump in $`l`$ gives a delta derivative);
otherwise $`l`$ vanishes there with nonzero one-sided slope and
gives a simple pole. No terms at other weights change these local
pole orders.

The upper bound follows from a fan triangulation using only the
original vertices, rooted at one extreme vertex. Every maximal
triangle uses that root and two consecutive polygon vertices. An
internal-level same-weight pair cannot be consecutive polygon
vertices because it would give a horizontal boundary edge there.
Thus every triangle in this fan uses at most one vertex of each
internal weight, and at most one or two of the extremes according
to their fiber dimensions. This gives the claimed upper pole
orders and the continuous test gives equality. For a rank-one
vector weight, choose a primitive integer direction along its
image line and factor out the weight of an origin vertex by a
monomial change of $`x`$; distinct scalar levels give distinct
Laurent monomials in $`q`$, preserving signs.

A reduced denominator of degree greater than three rules out
positivity by the $`q=1`$ specialization argument. If its degree
is three, the polygon is a triangle, or has two extreme vertices and
at most two vertices on one internal line, hence is the stated
quadrilateral or a triangle. The quadrilateral is compatibly
triangulated by the diagonal joining the extrema. Conversely a
compatible triangulation gives positivity, so there are no other
compatible polygons.

**Replays.** checks/replay_weighted_ehrhart_polygons.py reproduces
1,176 exact coefficient and reduced-denominator checks over all 168
convex polygons with vertices in the 3-by-3 integer grid and seven
weight directions. Exploratory 3-dimensional scans on a 3-by-3-by-3
grid found 362 instances with reduced denominator degree four, all
positive, and 794 with greater degree, all nonpositive. This is not
a proof of the converse outside the theorem's domains.

**Reproducibility (verification campaign).** From this directory,
`python3 checks/replay_weighted_ehrhart_polygons.py` (standard library,
about 0.2 s) prints `168 polygons, 1176 exact weighted numerator and
denominator checks passed`: for every convex lattice polygon in
$`\{0,1,2\}^2`$ and seven scalar weights it computes the first terms of the
weighted Ehrhart series exactly, multiplies by the predicted denominator,
cancels every factor that divides the numerator, and asserts both the
predicted reduced denominator and the predicted sign pattern.
`python3 checks/scan_weighted_ehrhart_polygons.py` (about 0.6 s) is a seeded
random scan of polygons in $`\{0,\dots,4\}^2`$ and prints a counter of
(reduced denominator degree, has a negative coefficient); in the replay all
degree-3 cases are nonnegative and all others have a negative coefficient.
The three-dimensional scans mentioned above are not bundled and could not be
replayed. All computation is SANITY-ONLY: the proofs do not use it.
