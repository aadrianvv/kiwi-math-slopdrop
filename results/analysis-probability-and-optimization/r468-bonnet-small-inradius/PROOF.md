# Small inradius in a Poisson hyperplane mosaic: all directional laws

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r468.md). This is not peer review or formal verification.

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. Question and answer

Let $d\ge2$. Write the intensity of the stationary Poisson hyperplane
process in the convention
$$
 \gamma\,\varphi(du)\,dh,\qquad
 H(u,h)=\{x:\langle u,x\rangle=h\},\qquad h>0,
$$
where $\gamma>0$ and $\varphi$ is an even Borel probability on
$S^{d-1}$ whose support spans $\mathbb R^d$. Write $Z$ for the
**typical cell** (the cell intensity Palm law, not the volume-biased
cell containing the origin). Denote inradius by $r$, number of facets
by $f$, and set $n_{\min}=\min\{n:\Pr(f(Z)=n)>0\}$. Call $\varphi$
*subspace-free* if it gives mass zero to every proper linear subspace.

[Bonnet, Q1 on p. 2](https://arxiv.org/pdf/1702.01964#page=2)
([Adv. Appl. Math. 95 (2018), 31–52](https://doi.org/10.1016/j.aam.2017.11.002))
asks about attaining $n_{\min}$ with high probability conditional
on small size. Here we answer Q1 for **size equal to inradius**,
with no regularity or general-position assumption on $\varphi$.

**Theorem 1.** The conditional law of $f(Z)$ given $r(Z)<a$
has a total variation limit as $a\downarrow0$. Moreover
$$
 \boxed{\quad
 \Pr(f(Z)=n_{\min}\mid r(Z)<a)\ \longrightarrow\ 1
 \quad\Longleftrightarrow\quad
 \begin{array}{l}
  \varphi\text{ is subspace-free, or}\\
  \varphi\text{ is supported on }d\text{ independent lines.}
 \end{array}
 \quad}                                                            \tag{1}
$$
The limit law and the associated shape limit, allowing degeneracies,
are given in §3. Section 5 gives an inradius rate formula in the
subspace-free case, including a universal lower bound of order
$\gamma a\log(1/(\gamma a))$.

**Prior scope.** Bonnet's Theorem 4.1 proves the simplex conclusion
for absolutely continuous laws, and Theorem 5.1 proves failure for
laws with an atom when $n_{\min}=d+1$.
[Schneider, Theorems 1 and 2](https://arxiv.org/pdf/1808.05432)
extends the inball representation and positive simplex conclusion
to subspace-free laws, also for lower-dimensional typical faces.
Independent lines give parallelotopes trivially. The new part of
the classification is the remaining necessity, including singular
non-atomic laws charging a proper subspace and cases with
$n_{\min}>d+1$. The proof gives a limiting law also on the negative
side. We do not classify arbitrary size functionals in (1).

## 2. A selected inball, including flat sets of maximizers

Write $B$ for the unit ball and
$\Phi(K)=\int h_K(u)\,\varphi(du)$, where $h_K$ is the support
function. For an ordered tuple $U=(u_0,\ldots,u_d)$ of unit vectors
let $\Delta(U)$ be the $d$-volume of its convex hull. Choose one
fixed generic vector $c$ as follows. For $\varphi^{d+1}$-almost
every affinely independent tuple, also for every choice of signs
that gives an affinely independent tuple, the ray $\epsilon c$,
$\epsilon>0$, must not lie in any facet hyperplane of its convex
hull passing through zero. This choice exists by Fubini, since for
each tuple only finitely many proper hyperplanes are forbidden.
Use the indicator
$$
 I_c(U)=\mathbf1\{\Delta(U)>0,\ \epsilon c\in
           \operatorname{int}\operatorname{conv} U
              \text{ for all sufficiently small }\epsilon>0\}.
$$
Thus zero may be on the boundary. Always center the cell at the
incenter maximizing $\langle c,x\rangle$ among all incenters.

Here is the representation. Draw $U$ with probability law
$$
 \frac{I_c(U)\Delta(U)\,\varphi^{d+1}(dU)}
      {\int I_c\Delta\,d\varphi^{d+1}}.                              \tag{2}
$$
Independently draw $r$ exponential of rate $\gamma$ and a fresh
hyperplane process $\eta$ with the stated intensity. Then the
selected typical cell and its inradius have the joint representation
$$
 Z_r=\{x:\langle u_i,x\rangle\le r,\ 0\le i\le d\}
       \cap \bigcap_{(u,h)\in\eta:\,h>r}
                    \{x:\langle u,x\rangle\le h\},
 \qquad r(Z_r)=r.                                                     \tag{3}
$$

To prove it, the hyperplanes are locally finite and their cells are
almost surely bounded. For instance, finitely many small directional
neighborhoods of support vectors positively span uniformly (take
both signs of a basis); around any fixed rational point these
neighborhoods almost surely supply an enclosing finite cage, and
every open cell contains a rational point.

For a cell given by outward facet constraints
$\langle v_j,x\rangle\le h_j$, the feasible ball parameters are
$(x,s)$ with $s\ge0$ and $\langle v_j,x\rangle+s\le h_j$.
This is a bounded polytope with positive maximum $s$. Almost surely
every positive-radius vertex has precisely $d+1$ active constraints,
with affinely independent normals. Indeed, any $d+2$ chosen oriented
planes having a simultaneous solution requires their signed offsets
to lie in a linear subspace of dimension at most $d+1$; their joint
offset measure is Lebesgue, even for atomic directions. The Poisson
factorial moment formula and finite sign choices exclude this
simultaneously for all tuples. The same argument on the direction
variables enforces the genericity property of $c$.

Maximize $s+\epsilon\langle c,x\rangle$ for sufficiently small
$\epsilon>0$. Since there are finitely many vertices this selects
the lexicographic maximizer, radius first. Its normal cone at a
positive-radius vertex is generated by $(u_i,1)$. Thus optimality
means $\epsilon c\in\operatorname{conv} U$, and by genericity the
point is in the interior for all sufficiently small $\epsilon$.
This gives uniqueness and exactly the selection test $I_c=1$,
even if the radius alone has a whole face of maximizers.

Count selected centers in a unit-volume window by the multivariate
Mecke formula, summing over both orientations of each of the
$d+1$ planes. For a single plane the orientation sum converts
$\gamma\varphi(du)\,dh$ on $h>0$ to the same density on the whole
signed line, by evenness. In the active offsets use the variables
$h_i=\langle u_i,x\rangle+r$ with Jacobian $d!\Delta(U)$, and
divide by $(d+1)!$ for ordering. Conversely an admissible tuple
with $r>0$ and no further planes meeting the open ball defines
exactly such a selected cell. Accidental extra tangencies are null;
each active plane is a facet since it touches the ball in a point
strictly inside every other constraint. Centering at $x$, the void
probability is $e^{-\gamma r}$, and the remaining process consists
of the fresh planes at distances greater than $r$. Thus the joint
intensity before normalization is
$$
 \frac{\gamma^{d+1}}{d+1}\,
       I_c(U)\Delta(U)\,\varphi^{d+1}(dU)\ e^{-\gamma r}\,dr\,dx
$$
with the cut kernel in (3). This has finite, positive mass per
unit volume (zero intensity would give no cells anywhere by
stationarity). Normalization proves (2)–(3). For translation-invariant
statistics the Palm law does not depend on the equivariant choice of
center, by the stationary intensity formula applied to the displacement
between the two centers.

## 3. The limit experiment

For $U$ from (2), let $P$ be the indices of the minimal face of
$\operatorname{conv} U$ containing zero, and put
$$
 m=|P|-1,\qquad W=\operatorname{span}\{u_i:i\in P\},\qquad
 E=W^\perp,\qquad \ell=d-m .
$$
Here $1\le m\le d$, the vectors in $P$ positively span the
$m$-space $W$, and the remaining $\ell$ vectors project to a basis
of $E$ by affine independence. Define
$$
 C=\{x:\langle u_i,x\rangle\le0,\ 0\le i\le d\}
   =\{x\in E:\langle u_i,x\rangle\le0,\ i\notin P\}.
$$
For $\ell>0$ this is a full-dimensional pointed simplicial cone in
$E$. Let $Z_0^\circ$ denote the **fresh zero cell** defined by all
the planes of $\eta$ on their origin sides, and set $K=C\cap Z_0^\circ$.

* For $\ell=0$ put $J=0$ and
  $Y=T/\Phi(T)$, where $T=\{x:\langle u_i,x\rangle\le1,\ \forall i\}$
  is a bounded simplex.
* For $\ell>0$, put $J$ equal to the number of facets of $K$ in $E$
  not on its original cone walls, and $Y=K/\Phi(K)$.

Then the conditional pair $(f(Z),Z/\Phi(Z))$ given $r(Z)<a$
converges in distribution to
$$
                         (d+1+J,Y).                                 \tag{4}
$$
For shape we use Hausdorff distance on compact convex sets, including
lower-dimensional sets. The discrete coordinate converges in total
variation. In particular $\ell>0$ gives a degenerate shape and
$J\ge1$, since $K$ is bounded with positive relative interior and
$C$ is unbounded.

Indeed couple the conditional radii to go to zero, using the same
$U,\eta$. The nearest plane of $\eta$ has strictly positive distance,
so eventually (3) is just $rT\cap Z_0^\circ$, with $T$ possibly
unbounded. For $\ell=0$ this is eventually $rT$. Otherwise these sets
decrease as $r$ decreases, with compact intersection $K$. Therefore
they converge to $K$ in Hausdorff distance. Its $\Phi$ is positive
since $\varphi$ is even and spanning and $K$ contains a nontrivial
segment. This proves the shape assertion.

For the count, the $d+1$ tangencies remain facets at every positive
radius in (3). Only finitely many fresh planes meet the compact
zero cell. For any one fresh plane $(u,h)$, intersect $C$ with all
the other fresh halfspaces. The support of this intersection in
direction $u$ almost surely does not equal $h$: the Mecke formula
integrates the independent continuous offset against a single
possible value, also harmless if support is infinite. This holds
simultaneously for all planes conditional on $U$. Thus a fresh
plane meeting $K$ cuts strictly. It has a point of equality in
the relative interior of $C$ satisfying all other fresh inequalities
strictly: interpolate from a small interior point to a point strictly
beyond the cut. This shows both that the plane contributes a facet
in $E$ and that it is a genuine $d$-dimensional cell facet in (3)
for all sufficiently small positive radii, since all original
tangency inequalities there are then strict. Conversely planes among
the finite candidates disjoint from $K$ are eventually absent.
Coincident restrictions giving duplicate facets are ruled out by
the same strict-cut test. Hence the count stabilizes almost surely
in this coupling, proving (4).

## 4. Proof of the classification

If $\varphi$ is subspace-free, $d$ independent samples are almost
surely linearly independent, so $m=d$ almost surely in (2).
Equation (4) gives $n_{\min}=d+1$ and the affirmative conclusion.
If $\varphi$ is supported on $d$ independent lines, every cell is a
parallelotope with $2d$ facets.

Now suppose neither alternative holds. Let $m_0<d$ be the least
dimension of a linear subspace $W_0$ having positive $\varphi$-mass
and set $\ell_0=d-m_0$. The restriction to its sphere, normalized
to a probability, is subspace-free there. We first show
$$
               \Pr(d+1+J\ge 2d+1-m_0)>0 .                           \tag{5}
$$
Take $m_0+1$ samples in $W_0$ forming a positive circuit there
(a minimally positively dependent spanning set). This has positive
probability: any $m_0$ of them are independent almost surely, and
among independent random sign flips the unique dependence can be
made positive. This argument includes $m_0=1$. Complete by
$\ell_0$ samples whose projections onto $W_0^\perp$ are a basis,
an event of positive probability by spanning. Choose their signs
so the projection of $c$ is a positive linear combination of the
projected basis. No coefficient is zero, by the genericity condition
on the faces containing $W_0$'s circuit. More explicitly, omitting
any one projected basis vector leaves a facet through zero, with
linear span the sum of $W_0$ and the span of the remaining lifts.
For small $\epsilon>0$, the required barycentric weights of the
extra normals at $\epsilon c$ are positive of order $\epsilon$;
the others are small perturbations of the original positive weights.
All these tuples have $\Delta>0$. By evenness this gives positive
probability under (2) of $W=W_0$ and $m=m_0$.

For each such tuple from the support, consider in $E$ the coordinates
$y_i=-\langle u_i,x\rangle$, $i\notin P$. Thus $C$ is the positive
orthant. The opposite normals $-u_i$ belong to the support.
Taking fresh planes close to those directions and offsets close to
one truncates the orthant into a small perturbation of the coordinate
box $0\le y_i\le1$, with all $\ell_0$ new facets active. This is
stable under sufficiently small perturbations: the cuts bound
$\max_i y_i$ uniformly by applying the cut with the maximal coordinate,
and each intended facet has a witness with all other inequalities
strict. Require one plane in each such neighborhood and no others
within an enclosing ball of fixed finite radius chosen for the tuple.
The conditional probability is positive. This proves (5).

It remains to see that
$$
                        n_{\min}\le 2d-m_0.                          \tag{6}
$$
Any positively spanning list of $q$ support directions gives
$n_{\min}\le q$: planes near these normals at offsets near one
bound a cell with at most $q$ facets, uniformly within some ball.
Prescribing just these planes there has positive probability for
the zero cell. If the corresponding typical-cell probability were
zero, stationarity and the intensity formula would exclude such
cells everywhere. In particular a positive circuit of rank $j$
in the support can be completed to a positive spanning list of size
$j+1+2(d-j)$ by adding both signs of complementary basis directions.

* If $m_0=1$, choose a basis in the support and one more support
  direction outside its $d$ lines. Its dependence on the basis,
  using only nonzero coefficients and choosing signs, gives a
  positive circuit of rank at least two. This gives (6).
* If $m_0\ge2$, the law has no atoms. Consider the nonzero
  projections of the support onto $W_0^\perp$. If these occupy
  more than $\ell_0$ lines, the preceding basis argument in the
  quotient produces a positive spanning list there of size at most
  $2\ell_0-1$. Lift it to support vectors and add a positive circuit
  of size $m_0+1$ in $W_0$. This spans positively because any
  remaining discrepancy lies in $W_0$.
* Otherwise the projections occupy exactly $\ell_0$ independent
  lines. Since there is positive mass outside $W_0$ and no atoms,
  two nonparallel support vectors $v,v'$ have proportional nonzero
  projections. Write $w=v-\lambda v'\in W_0\setminus\{0\}$ with
  $\lambda\ne0$. There is a basis of support vectors in $W_0$
  in which all coordinates of $w$ are nonzero: sample from the
  normalized restriction, noting that $w$ and any $m_0-1$ samples
  are independent almost surely by subspace-freeness there.
  This basis together with $v,v'$ has rank $m_0+1$ and a unique
  dependence with every coefficient nonzero. Choosing signs gives
  the required positive circuit.

This proves (6). Combined with (5) and (4), it proves necessity.

**Checks.** Two independent planar lines give four sides always.
With three planar lines $n_{\min}=3$ and both three and four have
positive limiting mass (respectively $m=2$ and $m=1$). In dimension
three, for a planar spanning law plus an atom pair on a transverse
line, every cell is a prism after a linear coordinate change.
If the planar support occupies at least three lines, $n_{\min}=5$
but the transverse atom gives $m=1$ with positive probability, and
two fresh cuts of the residual wedge give six facets with positive
limiting probability. With only two planar lines all cells are boxes
up to linear equivalence. These checks use only combinatorics under
the linear change, not invariance of inradius.

## 5. Inradius speed for arbitrary subspace-free laws

Put $v=\gamma a$ and $X=\Phi(T)$ under (2), now in the subspace-free
case. The residual planes that cut $rT$ have Poisson mean
$\gamma r(X-1)$. At least one cut is equivalent to a nonsimplex,
since the original tangencies survive. Hence
$$
 \Pr(f(Z)>d+1\mid r(Z)<a)
 =\frac{\int_0^v e^{-t}\mathbb E[1-e^{-t(X-1)}]\,dt}{1-e^{-v}}
 \ \sim\ \mathbb E g(v(X-1)),\qquad
 g(z)=1-\frac{1-e^{-z}}z,\quad g(0)=0.                              \tag{7}
$$
This restates Bonnet's inball identity in the present setting.
The following planar-projection argument shows that the order
cannot be smaller than logarithmically enhanced linear.

Let $Y_1,\dots,Y_{d-1}$ be independent with law $\varphi$.
Write $B_*$ for their $(d-1)$-dimensional parallelepiped volume
and $n$ for either unit normal to their span. Put
$$
 b(t)=\mathbb E\big[B_*\,\varphi\{u:|\langle u,n\rangle|\le t\}\big].
$$
For positive constants depending on the law and dimension, for
$x$ large,
$$
     c\, b(c/x)\ \le\ \Pr(X>x)\ \le\ C\,b(C/x).                      \tag{8}
$$
To verify this, start with $d+1$ independent directions and
put $D_i$ equal to the absolute determinant omitting $i$,
$M=\sum_iD_i$. Almost surely all $D_i>0$. Of the independent
sign flips, exactly two make the dependence positive. In either
case $\Delta=M/d!$ by expansion in minors, and the two simplices
are reflections, with the same $X$ by evenness. Thus we can orient
the sample for positive dependence and use weight $M/\mathbb E M$.

Let $x_i$ be the vertex of $T$ opposite $u_i$ and
$B_{ij}$ the parallelepiped volume omitting $i,j$. Then
$$
 \frac{D_j}{D_i}\le|\langle u_i,x_i\rangle|
       =\frac{M-D_i}{D_i},\qquad
 \|x_i\|\le\sum_{j\ne i}\frac{B_{ij}}{D_i}.
$$
These follow from the positive dependence and Cramer's rule.
Moreover $X$ is comparable to $\max_i\|x_i\|$: for unit $w$ the
quantity $\int\langle u,w\rangle_+\,\varphi(du)$ has a positive
minimum by compactness, spanning and evenness. For the upper
bound take $i$ maximizing vertex norm, then $j$ maximizing $B_{ij}$.
We have $M\le(d+1)B_{ij}$ by determinant expansion bounds, and
$D_i/B_{ij}=|\langle u_j,n_{ij}\rangle|$ with $n_{ij}$ a unit normal
to the other $d-1$ vectors. Sum over the finitely many choices,
using the original independent unoriented samples (signs do not
affect absolute values). This gives the upper bound in (8).
For the lower bound fix $i,j$. Given the other $d-1$ vectors,
the extra sample $u_i$ has a uniformly positive chance to make
$D_j\ge c_1 B_{ij}$, by the same positive minimum. Independently
ask for $D_i<c_2 B_{ij}/x$, with $c_2$ sufficiently small. Then
$X>x$ and $M\ge c_1B_{ij}$, giving (8) with possibly smaller $c$.

Finally $b(t)\ge c_3t$ for all small $t$. First take $d-2$ samples
of parallelepiped volume bounded below on an event of positive
probability (use volume one for the empty list). Project two more
samples independently onto the orthogonal two-plane. Each projection
has a uniformly positive chance of length bounded below, again by
spanning and compactness. Partition their angles into $O(1/t)$ bins
of width at most $t$. By Cauchy–Schwarz the probability of two such
good lengths and a common bin is at least $c_4 t$. Then the first
$d-1$ vectors have $B_*$ bounded below, and the final sample is
within distance $t$ of their span. This proves the lower bound.

Since $g(z)\asymp \min(z,1)$, integrating (8) and using (7) gives
$$
 \Pr(f(Z)>d+1\mid r(Z)<a)
   \ \asymp\ v\int_v^1 b(t)\,\frac{dt}{t^2}
   \ \ge\ c_5 v\log(1/v).                                          \tag{9}
$$
Indeed in the lower tail integral the change of variables $t=c/x$
covers $[v,c']$ and in the upper one $t=C/x$ uses only $[v,1]$ up
to bounded terms, taking $c\le1\le C$. The bounded terms are absorbed
by logarithmic divergence. This proves, in particular, sharpness of
the upper **order** in [Bonnet's Example 2](https://arxiv.org/pdf/1702.01964#page=4)
under the bounded-density assumption of his Theorem 4.3, since
then $b(t)=O(t)$. No bounded-density upper estimate for all
absolutely continuous laws is implied.
