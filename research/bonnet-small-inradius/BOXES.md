# Bonnet's minimal-facet question: a box test for all motion-invariant sizes

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. The test

Use [the typical Poisson hyperplane cell model](PROOF.md) in
dimension $d\ge2$, at intensity one, with **arbitrary** even
spanning directional probability $\varphi$. Write $Z$ for the
typical cell, $F$ for its number of facets and $n_{\min}$ for
the least count of positive probability. Let $S$ be an increasing,
continuous, rigid-motion invariant homogeneous functional of degree
one with $S(B)>0$ on the unit ball. A size of any positive degree
can be replaced by its degree-one root; scale the threshold by
$\gamma$ at intensity $\gamma$. Write $E_a=\{S(Z)<a\}$ and
$p(a)=\Pr(E_a)$.

This is a criterion for [Bonnet's Q1](https://arxiv.org/pdf/1702.01964#page=2)
under the stated motion invariance of the size. It does not require
regular variation or any power-law structure of the size on thin
boxes. It does not claim a classification for orientation-dependent
sizes. The affirmative mean-width-comparable and subspace-free
regimes are already covered by Bonnet's Theorem 3.1 and
[Schneider's Theorem 2](https://arxiv.org/pdf/1808.05432),
respectively.

Draw $d+l$ independent directions from $\varphi$, $1\le l\le d$.
When the first $d$ form a basis, let $S_i$ be the set of nonzero
coordinates of the $i$-th extra direction in this basis.
Set $R_0=0$ and $R_i=|S_1\cup\cdots\cup S_i|$. Use the finite set
of **strict flags** $\Pi=(R_1,\ldots,R_l)$ of positive sampling
probability, meaning $0<R_1<\cdots<R_l\le d$. Put
$$
  m_i=R_i-R_{i-1},\qquad \ell=d-R_l,\qquad q(\Pi)=d+l+\ell .
$$
For $0<t_1<\cdots<t_l<1$, take a rectangular box $B_\Pi(t)$
with $m_i$ sides of length $t_i$ and $\ell$ sides of length one.
Define
$$
 \begin{aligned}
 J_\Pi(a)&=\int_{0<t_1<\cdots<t_l<1}
                    \mathbf1_{\{S(B_\Pi(t))<a\}}\,dt,\\
 J(a)&=\sum_\Pi J_\Pi(a),\qquad
 J_{\rm bad}(a)=\sum_{\Pi:q(\Pi)>n_{\min}}J_\Pi(a).
 \end{aligned}
$$
These are ordinary integrals of values of $S$ on boxes, involving
no facet-activity tests or directional weights.

**Theorem.** Every strict flag satisfies
$n_{\min}\le q(\Pi)\le2d$. As $a\downarrow0$,
$$
 \begin{gathered}
                  p(a)\asymp J(a),                                  \tag{1}\\
 \boxed{\quad
 \Pr(F=n_{\min}\mid E_a)\longrightarrow1
        \quad\Longleftrightarrow\quad J_{\rm bad}(a)=o(J(a)).
 \quad}                                                              \tag{2}
 \end{gathered}
$$
The comparison constants in (1) may depend on the model. In
particular the answer depends on the directional law only through
the admissible flags and $n_{\min}$. The latter can also be read
from the support: it is the least number of support directions
positively spanning the whole space. In fact such a list gives
an upper bound by [§4 of the main proof](PROOF.md), and a bounded
cell furnishes such a list from its facets almost surely.

## 2. Realizing a strict flag

For every fixed $C>0$ and every strict flag,
$$
      J_\Pi(Ca)\le C_{\Pi,C}\Pr(E_a,F=q(\Pi)).                         \tag{3}
$$
Here and below the comparison constants are independent of $a$.
We give the construction to make explicit why overlapping supports
cause no obstruction.

Fix a positive-probability coordinate pattern for the flag. Write
$u_j$ for the basis directions, $B$ for the basis row matrix and
$v_i=\sum_j b_{ij}u_j$ for the extra normals. By evenness we can
require $b_{ij}<0$ on $G_i=S_i\setminus\bigcup_{k<i} S_k$, a
nonempty set, for $i=1,\ldots,l$. Indeed assign each covered
basis vector its sign at its first occurrence; averaging over
independent signs gives positive probability. We impose no signs
on the old coordinates. Add $\ell$ extra normals close to the
negatives of the uncovered basis vectors. The required neighborhoods
have positive conditional probability since the draws are almost
surely in the symmetric support.

Use the [fixed-basis typical-cell integral](VOLUME.md) of §2 there,
writing $s_i$ for the signed offsets of the extra inequalities and
setting the basis offsets to zero by translation. Its density on
bounded full-dimensional polytopes with all $q=q(\Pi)$ facets
active, relative to the iid direction law and Lebesgue measure
in signed offsets, is
$$
            \frac{|\det B|}{\lambda_{\rm cell}\,q!}\,
                          e^{-\Phi(P)},\qquad
      \Phi(P)=\int h_P\,d\varphi,                                    \tag{4}
$$
where $\lambda_{\rm cell}$ is cell intensity. We do not require
this basis to win any determinant comparison for the lower bound.

Choose small constants $\epsilon,\eta>0$. In this integral set
$$
       s_i=\eta\epsilon^{l+1-i}t_i\quad(1\le i\le l),\qquad
       s_{l+1},\ldots,s_{l+\ell}\in[\eta,2\eta].
$$
In nonnegative coordinates $y_j=-\langle u_j,x\rangle$ the first
$l$ extra constraints are
$$
   \sum_{j\in G_i}|b_{ij}| y_j
          \le s_i+\sum_{j\in\bigcup_{k<i}G_k} b_{ij}y_j.
$$
Scale by writing $y_j=s_i y'_j$ on $G_i$ and $y_j=\eta y'_j$
on residual coordinates. After division by $s_i$ the old-coordinate
terms have coefficients $O_U(\epsilon)$; after division by $\eta$
the residual constraints are close to coordinate upper bounds
between one and two. Thus the scaled system is uniformly close to
a product of orthant simplices and a residual box. Boundedness,
strict interior and strict witnesses for all facets persist, as
shown in [§6 of the intrinsic-volume proof](INTRINSIC.md): use
compactness of the residual offset range, the trivial recession
cone, and perturb each relative interior witness slightly on its
own moving hyperplane. This works for sufficiently close residual
directions and sufficiently small $\epsilon$, uniformly over the
ordered $t_i$.

The image under $B^{-1}$ of the resulting enclosing coordinate
box lies inside a rotated translated copy of $C(U)\eta B_\Pi(t)$,
by enclosing the box in a diagonal ellipsoid and bounding its
ordered singular values using $\|B^{-1}\|$. Choose $\eta$ so small
that $C(U)\eta C\le1$. Then every $t$ counted in $J_\Pi(Ca)$
gives $S(P)<a$. The offset Jacobian is a positive constant and
(4) is bounded below by a positive constant since the polytopes
stay bounded. All choices can be made on a positive-measure
set of tuples with common constants: first bound $\|B^{-1}\|$
above and all new $|b_{ij}|$ away from zero on such a set, then
use compactness of the resulting coefficient ranges and choose
the residual neighborhoods sufficiently small. Thus (3) follows
by integration. This also realizes $q(\Pi)$ facets with positive
probability, proving $n_{\min}\le q(\Pi)$; the other inequality
is immediate from $R_l\ge l$.

## 3. Upper estimates and the threshold issue

By [the finite-plane theorem (1)](FINITE.md), for a
dimension-only constant,
$$
       p(a)\le C_d\sum_{q=d+1}^{2d}\Pr(E_a,F=q).
$$
For each fixed $q$, dilating the positive offsets by $T\ge1$ in
[formula (3) of that proof](FINITE.md) gives
$$
      \Pr(E_{Ta},F=q)\le T^{q-d}\Pr(E_a,F=q),
$$
because the inverse volume contributes $T^{-d}$ and the exponential
factor can only decrease. Consequently
$$
                  p(Ta)\le C_d T^d p(a)\qquad(T\ge1).               \tag{5}
$$
This is uniform in the size and directional law. We will not
assume doubling of an individual $J_\Pi$.

For $q=d+m\le2d$ partition (4) by the descriptors of the
[angular lemma](ANGULAR.md), including the basis choice. On each
part fix the signs of the $s_i$ and relabel so that
$r_i=|s_i|/W_i$ are increasing. The weights depend only on the
normals and descriptor. By the lemma and by $\Phi$ controlling
diameter, the density in $r$ is at most
$$
 C|\det B|\prod_{i=1}^m W_i \ e^{-c\sum_i r_i}
                      \le C' e^{-c\sum_i r_i}.                      \tag{6}
$$
Moreover $P$ contains a rigid copy of the box with sides
$$
       c_0 w_j,\qquad w_j=\min\big(1,\min_{i:j\in S_i} r_i\big).
                                                                         \tag{7}
$$
An uncovered coordinate in a reduced list is assigned width one.
For almost all tuples, every ordered sublist with strict increases
has an admissible flag, since only finitely many choices and
coordinate sets are involved.

Discard $r_i>1$ and any row that brings no new coordinate in the
remaining order. This does not change $w$. Integrate discarded
variables using (6), dropping their order constraints for an
upper bound. If the retained list is empty then (7) gives a
positive constant lower bound for $S(P)$, impossible for small $a$.
Otherwise the retained variables must be counted by
$J_\Pi(a/c_0)$ for their strict flag. This proves
$$
                       p(a)\le C J(a/c_0)
$$
for small $a$, taking $c_0\le1$. The same upper estimate holds
for the integral on **each fixed tuple and part**, without
integrating directions, and remains true with half the exponential
decay in (6).

Apply this at threshold $c_0 a$ and use (5); together with (3)
this proves (1). It proves necessity in (2) by summing (3) for
the bad flags at $C=1$. Moreover, if $J_{\rm bad}(a)=o(J(a))$,
then for every fixed $C>0$,
$$
                 J_{\rm bad}(Ca)=o(p(a)),\qquad
                 J(Ca)=O(p(a)).                                     \tag{8}
$$
Indeed use (1), (5) and monotonicity. Thus the shift of threshold
by constant factors is harmless **for the needed comparisons**,
without assuming regular variation.

## 4. A positive fraction of nonminimal cells would expose a flag

Suppose the right side of (2) holds but the left side fails.
By the finite-plane bound there are a fixed $q=d+m$ with
$n_{\min}<q\le2d$ and a sequence $a\downarrow0$ on which
$\Pr(E_a,F=q)/p(a)$ is bounded below by a positive constant.
The same is true for some fixed descriptor, signs and order on
a subsequence, integrating over normals. We can restrict to
$0\le r_i\le T$ for a fixed sufficiently large $T$: outside this
cube use half the exponential decay from (6) for an
$O(e^{-cT/2}J(a/c_0))$ bound. By §3 and (8) the integrals for
each fixed tuple divided by $p(a)$ are uniformly bounded. Reverse
Fatou therefore gives a fixed tuple with positive limsup, which
we may take in the support and with all its strict subflags
admissible. All coefficients and weights are now fixed.

On the compact cube take the finite measures given by (4) in the
$r_i$ variables on this part, with all chart and event conditions
and divided by $p(a)$. Extract a subsequential weak limit $\mu$
of positive total mass. It is supported on the ordered cube.
It gives zero mass to $r_1>0$, since (7) prevents $E_a$ when
$r_1$ stays bounded below. Hence for some $1\le l\le m$ it gives
positive mass to the stratum
$$
             r_1=\cdots=r_l=0,\qquad r_{l+1}>c_1                    \tag{9}
$$
for a fixed $0<c_1<1$, omitting the last condition when $l=m$.

Remove from the first $l$ rows all that bring no new coordinate,
keeping a strict flag $\Pi$ and removing $b$ rows. In the region
$r_l<\delta<c_1$, $r_{l+1}>c_1$, the box in (7) still has at
least constant times the side lengths prescribed by that flag:
residual coordinates have width at least $c_1$. By (6), for
any relatively open restriction $O$ on the residual variables
in $[0,T]^{m-l}$ with first coordinate $>c_1$, the normalized
mass of $r_l<\delta$ and residuals in $O$ is at most
$$
        C_{c_1}\,\delta^b\,\frac{J_\Pi(C_{c_1}a)}{p(a)}
                                      \operatorname{Leb}(O).        \tag{10}
$$
Indeed the removed variables each have available length at most
$\delta$, and one may drop all their ordering restrictions. Use
the trivial one-point convention if there are no residuals.
By the open-set inequality for weak convergence and (8), (10)
forces $b=0$ by sending $\delta\downarrow0$. It also forces
$q(\Pi)=n_{\min}$ since a bad flag would have vanishing relative
mass for every fixed $\delta$. Finally (10) shows that the
projection of the restriction of $\mu$ to (9) onto its residual
variables is absolutely continuous, by bounding its mass on
all such open sets by a constant times their Lebesgue measure.

## 5. Vanishing supports, not merely vanishing signed offsets

One cannot infer that facet supports collapse just because
the signed offsets $s_i$ tend to zero. Here we use the stronger
inequality in [the angular lemma (1)](ANGULAR.md). Denote by
$h_j$ the basis supports and by $h_i^{\rm ex}$ the extra supports
measured from the vertex average. For fixed $\rho>0$, on
$h_i^{\rm ex}\ge\rho$ the bound
$$
       h_j\ge c\min_{k:j\in S_k} h_k^{\rm ex}/W_k,\qquad
                       |s_k|\le(d+1)h_k^{\rm ex}
$$
permits deletion of row $i$ in (7) at the price of a constant
factor depending on the fixed tuple and $\rho$. Indeed its own
term is at least $\rho/W_i$, while the other terms are at least
$r_k/(d+1)$, and widths are capped at one. The lemma gives the
inscribed box directly from the $h_j$. On also restricting
$r_i<\delta$, integration in $r_i$ costs at most $\delta$.
The remaining ordered variables give the same strict-flag bound
as in §3, with modified fixed constants. If none remain, the
size is bounded below by a fixed positive constant. Using (8)
we conclude that for all sufficiently small $a$ the normalized
mass of
$$
                  r_i<\delta,\quad h_i^{\rm ex}\ge\rho
$$
is at most $C_{U,\rho}\delta$ for each $i\le l$.

Select a point of the support of the measure restricted to (9)
which belongs to that stratum and has generic residual offsets:
none are zero, and no two residual rows projecting to the same
oriented ray have equal offsets after positive normalization.
Include the residual basis bounds of offset zero in this comparison.
Such points exist by the absolute continuity just proved, since
the extra offsets are fixed signed multiples of distinct residual
variables and the projected residual basis is independent. Here
the projection is onto the orthogonal complement of the span
$W$ of the $R_l$ covered basis vectors.

There is a sequence of valid configurations converging in $r$
to this point with $h_i^{\rm ex}\to0$ for all $i\le l$. In fact
take a shrinking sequence of open neighborhoods of the point.
Each has some mass $b_0>0$ on (9). At a given step fix
$\rho$ tending to zero with the step number, and choose $\delta$
so small that $lC_{U,\rho}\delta<b_0/2$. Intersect the neighborhood
with $r_l<\delta$; this still has limiting mass at least $b_0$.
By the open-set inequality there are arbitrarily late configurations
in this intersection avoiding all the exceptions just bounded.
This gives the required sequence.

By determinant maximality in the chart,
$|b_{ij}|h_j\le h_i^{\rm ex}$. Thus every covered basis support
vanishes. The width in that direction is at most
$\binom qd h_j$ by the vertex-average bound of the angular lemma,
and the facet itself has coordinate zero in the signed chart.
Hence all covered coordinates tend uniformly to zero on the
whole polytope.

## 6. Contradiction on residual rays

As in [§7 of the intrinsic-volume proof](INTRINSIC.md), sign the
first $l$ extra normals and covered basis directions using the
first-occurrence rule of §2. These $l+R_l$ support directions
positively span $W$: in each new quotient the negative
combination and the new basis vectors positively span, and the
earlier span is already in the positive cone. If $\ell>0$ the
nonzero support projections onto $W^\perp$ must therefore occupy
exactly $\ell$ independent lines. Otherwise a projected basis and
a vector outside those lines give a circuit of rank at least two.
Sign the circuit positively and add opposite pairs on complementary
basis directions to obtain at most $2\ell-1$ positive spanning
directions in the quotient. Lift these, append the signed prefix,
and obtain $n_{\min}\le q(\Pi)-1$, impossible.

Return to the actual orientations in the sequence of §5. Of the
residual rows a zero projection with nonzero limiting offset
cannot stay active, since covered coordinates vanish uniformly.
Among parallel projections in the same orientation only the
tightest can stay active: rescale to identical residual linear
forms, and use the nonzero limiting gap in the offsets while the
covered-coordinate terms tend uniformly to zero. There are at most
$2\ell$ oriented rays, counting also the residual basis bounds.
This holds also when $\ell=0$, with no residual facets. Hence
$$
                  q\le R_l+l+2\ell=q(\Pi)=n_{\min},
$$
the desired contradiction. This proves sufficiency and completes
the test.
