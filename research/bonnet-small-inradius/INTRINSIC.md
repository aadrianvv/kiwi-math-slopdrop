# A flag formula for small intrinsic volumes and their products

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. Statement

Use the [typical-cell model](PROOF.md) of a stationary Poisson
hyperplane mosaic in $\mathbb R^d$, $d\ge2$, at intensity $\gamma$
with arbitrary even spanning directional probability $\varphi$.
Let $Z$ denote the typical cell, $F$ its facet count and
$n_{\min}$ the least count of positive probability. Consider
$$
   S(P)=\prod_{j=1}^d V_j(P)^{\alpha_j},\qquad
   \alpha_j\ge0,\qquad \beta=\sum_{j=1}^d j\alpha_j>0,
$$
omitting zero powers, where $V_j$ are intrinsic volumes. Equivalently
use the classical Kubota normalization
$$
 V_j(P)=\frac{\binom dj\kappa_d}{\kappa_j\kappa_{d-j}}
 \int_{\mathrm{Gr}(d,j)}|\operatorname{proj}_E P|_j\,dE
$$
with invariant probability and unit ball volumes $\kappa_i$.
This includes ordinary volume, surface area up to a constant,
and mean width up to a constant. We address
[Bonnet's Q1 and Q2](https://arxiv.org/pdf/1702.01964#page=2).
His [Theorem 3.1](https://arxiv.org/pdf/1702.01964#page=8)
already treats sizes whose degree-one root dominates mean width,
including $V_1$; his Theorem 4.1 and
[Schneider's Theorem 2](https://arxiv.org/pdf/1808.05432) give
the simplex regime for absolutely continuous and subspace-free
laws, respectively. Here we allow singular or atomic laws, even
when simplices have probability zero.

Draw $2d$ independent directions. When the first $d$ are independent
as vectors, use them as an ordered basis. For the remaining $d$
directions let $S_i\subset\{1,\ldots,d\}$ be the nonzero coordinate
sets in that basis, indexed in order $i=1,\ldots,d$. Consider
**only the finitely many patterns** $(S_1,\ldots,S_d)$ of positive
probability. For one such pattern put
$$
 R_0=0,\qquad R_l=|S_1\cup\cdots\cup S_l|,\qquad
 g_l=g(R_l),\qquad g(r)=\sum_{j=1}^d\alpha_j(r-d+j)_+ .
$$
Define
$$
            \lambda=\min_{\text{patterns},\ l:\ g_l>0} l/g_l .
$$
It lies in $(0,d/\beta]$: with positive probability a basis is
drawn and the next draws are close enough to those basis directions
to cover every coordinate. Call $l$ **critical** if $g_l>0$ and
$l/g_l=\lambda$. Let $s\ge1$ be the largest number of critical
indices in one pattern. Among the patterns with $s$ such indices,
called leading, let $K$ denote the last critical index in each,
and set
$$
   \ell=d-R_K,\qquad q_*=d+K+\ell,\qquad
   q_{\max}=\max_{\text{leading patterns}} q_* .
$$
Here $\ell,q_*$ are pattern dependent. Each of the first $K$ rows
has a coordinate private to it among these $K$ rows: otherwise
omitting it gives the same $R_K$ at a smaller positive index,
contradicting minimality. Indeed the resulting prefix still occurs
with positive probability, by omitting a draw and extending by
fresh draws. In particular $R_K\ge K$ and $q_{\max}\le2d$.

**Theorem.** Put $v=\gamma^\beta a$. For a positive finite constant
depending on the directional law and the powers, as $v\downarrow0$,
$$
  \Pr(S(Z)<a)\ \sim\ c_{\varphi,\alpha}
     v^\lambda \big(\log(1/v)\big)^{s-1}.                            \tag{1}
$$
Conditionally on $S(Z)<a$, the count $F$ has a total variation
limit with positive mass at every $q_*$ above, and
$$
 \boxed{\quad
   \Pr(F=n_{\min}\mid S(Z)<a)\longrightarrow1
                  \quad\Longleftrightarrow\quad n_{\min}=q_{\max}.
 \quad}                                                              \tag{2}
$$
There is joint weak convergence with the shape
$\widehat Z=(Z-b(Z))/\Phi(Z)$ of [the volume proof](VOLUME.md),
using the Steiner point $b$, $\Phi(P)=\int h_P\,d\varphi$ and
Hausdorff distance, admitting lower-dimensional limits. The limit
is specified by the integrals below. On each contributing part
it has dimension $\ell$ if $\ell>0$ and otherwise $R_K-R_{K'}$,
where $K'$ is the penultimate critical index, or zero if absent.
These are statements about the **typical cell**, not the cell
containing a fixed point.

## 2. Signed offsets, box volumes and flags

Scale to intensity one and threshold $v$. For fixed $q=d+m$ use
the signed-offset formula in [§2 of the volume proof](VOLUME.md).
Briefly, partition the integral over $q$ independent normals into
the descriptors of the [angular lemma](ANGULAR.md), including a
choice of basis. Relabel its $d$ unit normals first, writing $B$
for their row matrix and $D=|\det B|$. Renumber the extra normals
as $v_i=\sum_{j=1}^d b_{ij}u_j$, $i=1,\ldots,m$, with coordinate
sets $S_i$. Write $P(t)$ for the intersection of
$$
          \langle u_j,x\rangle\le0,\qquad
          \langle v_i,x\rangle\le t_i .
$$
The contribution to the probability times the cell intensity is
$$
 \frac1{q!}\int d\varphi^q(U)\ D\int_{\mathbb R^m}
      \mathbf1_{\mathcal A,\ S(P(t))<v}\ e^{-\Phi(P(t))}\,dt,       \tag{3}
$$
where $\mathcal A$ requires a bounded full-dimensional polytope
with all $q$ distinct facets active, and the chosen descriptor.
The determinant is exactly the translation Jacobian, since the
volume of permissible translations cancels the inverse volume
in [the finite-plane formula (3)](FINITE.md). One may insert a
bounded continuous test of the shape.

On a part use the fixed weights of the angular lemma and split
by signs and increasing order of $r_i=|t_i|/W_i$, relabeling
the extra rows in this order. Ties and zeros are null. Then
$$
 D\prod_i W_i\le C_{d,q},\qquad
 e^{-\Phi(P(t))}\le e^{-c\sum_i r_i},                                \tag{4}
$$
since $W_i\ge1$ and $|t_i|\le(d+1)\operatorname{diam}P$, while
$\Phi$ controls diameter for each fixed even spanning law by
testing on segments. Moreover $P$ contains a rotated translated
box of sides $c w_j$, where $w_j=\min(1,\min_{i:j\in S_i}r_i)$.
Every prefix of length at most $d$ in these orders occurs in a
positive-probability pattern almost surely; there are only finitely
many choices for each $q$. The ratios beyond index $d$ cannot be
critical or smaller since $g_l\le\beta$. Thus the number of
critical indices is always at most $s$.

Let $h$ be the number of $r_i<1$ and put
$$
 \tau_i=-\log r_i\quad(i\le h),\qquad \tau_{h+1}=0,\qquad
 z_l=\tau_l-\tau_{l+1}\quad(1\le l\le h).
$$
The Jacobian in these coordinates is $\exp(-\sum_{l\le h}l z_l)$.
For $L_j=-\log w_j$, the number of $L_j$ above a level
$u\in(\tau_{l+1},\tau_l)$ is $R_l$. The negative log of the
product of the largest $j$ sides is therefore
$\sum_{l\le h}(R_l-d+j)_+z_l$: at each level discard the largest
$d-j$ logarithms first.

The $j$-th intrinsic volume of any box is comparable, in dimension
constants, to the product of its largest $j$ sides. For example
the lower bound follows by projecting the corresponding face onto
planes in a fixed neighborhood of its span. For the upper bound
triangulate the projected convex hull of the box vertices; each
simplex determinant expands into bounded multiples of products of
$j$ distinct sides, and the number of simplices is bounded.
Consequently
$$
       S(P(t))\ge c\exp\Big(-\sum_{l\le h}g_l z_l\Big).              \tag{5}
$$

## 3. Uniform integration at the leading scale

Write $H=\log(1/v)\ge1$. Let $I$ be the set of critical indices
among $1,\ldots,h$ and $k=|I|$. If $k=0$ choose $\delta>0$ such
that $l>(\lambda+\delta)g_l$ for all $l\le h$. By (5) the required
event implies $\sum g_l z_l>H-C$, so exponential tilting by
$\lambda+\delta$ and (4) bound its integral by
$O(e^{-(\lambda+\delta)H})$.

If $k\ge1$ set
$$
 Y=\sum_{l\in I}g_l z_l=H+y,\quad
 z_l=Yp_l/g_l\quad(l\in I),\quad
 A=\sum_{l\le h,\ l\notin I}g_l z_l .
$$
Here $p_l>0,\sum p_l=1$ and $y>-H$. Use Lebesgue measure in the
first $k-1$ simplex coordinates, point mass one for $k=1$.
Suppressing the optional test of shape, the integrand in (3)
divided by $e^{-\lambda H}H^{s-1}$ becomes
$$
 \begin{aligned}
 &\frac{D\prod_i W_i}{q!\prod_{l\in I}g_l}\,
 H^{k-s}(1+y/H)^{k-1}\,
 \exp\Big(-\lambda y-\sum_{l\le h,\ l\notin I}l z_l\Big)\\
 &\hspace{15mm}\cdot
 \mathbf1_{\{y>-H\}}\mathbf1_{\mathcal A,\ S(P(t))<e^{-H}}
                   e^{-\Phi(P(t))}.                                 \tag{6}
 \end{aligned}
$$
Integrate against $d\varphi^q(U)\,dp\,dy$ and the remaining
$d z_l$ and $dr_i$ for $i>h$, retaining the order restrictions.
All sign, order and descriptor choices are included once.
A majorant independent of the directions is
$$
 C(1+y_+)^{k-1}e^{-\lambda y}
 \mathbf1_{\{y\ge-C-A\}}
 \exp\Big(-\sum_{l\le h,\ l\notin I}l z_l-c\sum_{i>h}r_i\Big).
$$
Indeed use (4) and (5). Integrating in $y$ costs at most
$C'e^{\lambda A}$, and each noncritical $l$ has
$l-\lambda g_l>0$. There is no inverse angular moment needed.
This proves domination and vanishing of all terms with $k<s$.

## 4. Pointwise limits, including intrinsic volumes

In (6) with $k=s$, fix the tuple, the simplex point, the
noncritical gaps and the remaining $r_i$. Regard the offsets as
functions of $Y=H+y$; each is a constant times a real exponential
of nonpositive exponent in $Y$, independent of $y$ otherwise.
Feasibility, distinct activity and the descriptor are determined
by polynomial sign tests for fixed normals, as in the angular
lemma. Each tested polynomial becomes a finite sum of real
exponentials, hence is identically zero or has fixed eventual sign.
Thus the polytope eventually fails the chart, or it is eventually
valid with a stable vertex list, each vertex a finite sum of
decaying or constant vector exponentials by solving subsystems.
In the latter case the vertex list converges and so does $\Phi$.

For $1\le j\le d$ take the finite list of exterior products
of the $j$ edges from a vertex of every $j$-simplex on this
vertex list. For the resulting exponential sums let $\omega_j$
be the smallest decay exponent with nonzero vector coefficient
after collecting equal exponents. It exists because the polytope
is full-dimensional at finite large $Y$. Multiplication by
$e^{\omega_jY}$ gives convergent wedges, at least one with nonzero
limit. For each fixed $j$-plane the projected signed simplex
volumes are linear evaluations of such wedges up to constants.
Their signs stabilize, and so the projected hull volume times
$e^{\omega_jY}$ converges. To see the latter directly, reconstruct
the projected hull's face list by supporting hyperplane tests on
subsets of the projected vertices, handling coincidences by fixed
tie breaking. Affine ranks and all side tests stabilize by the
same exponential argument. A pulling triangulation then uses a
fixed list of simplices eventually. The scaled volume is bounded
by the sum of all absolute scaled simplex volumes, uniformly in
the plane. It has positive limit on an open set of planes by
projecting a simplex with nonzero limiting wedge. The projection
integral therefore gives
$$
        V_j(P(t))\sim c_j e^{-\omega_jY},\qquad 0<c_j<\infty .
$$
Similarly, subtracting one vertex and scaling by $e^{\omega_1Y}$
gives a Hausdorff limit of positive diameter by the edge statement.
Translation invariance of the normalized shape and continuity
give convergence of $\widehat P(t)$.

It follows that $S(P(t))\sim c_*e^{-\omega Y}$ with
$\omega=\sum\alpha_j\omega_j$ and $c_*>0$. Inequality (5)
forces $\omega\le1$. For $\omega<1$ the size indicator in (6)
vanishes eventually. For $\omega=1$ it tends to
$\mathbf1_{\{y>\log c_*\}}$ except at the single equality,
a null set because the path in $Y$, hence $c_*$, was independent
of $y$. This proves convergence of (6) by dominated convergence,
with any bounded continuous test. The limiting measure for each
$q$ is obtained by summing these limiting integrals and dividing
by the cell intensity. We will normalize their sum to give the
conditional limit.

## 5. Which coordinates collapse?

Work on a path giving nonzero limiting weight in (6). Write $h'_j$
for basis supports measured from the vertex average $z$. The angular
lemma gives $h'_j\ge c w_j$ and also an inscribed rotated box with
side lengths $c h'_j$. Let $a_j=\log^+(1/h'_j)$ and
$M_j=\min(a_j,L_j)$. For $b=(b_1,\ldots,b_d)\ge0$ put
$$
             G(b)=\int_0^\infty
                       g(\#\{j:b_j\ge u\})\,du .
$$
The same box argument as in (5), now on the sides $\min(1,h'_j)$,
gives $H-O(1)\le G(a)$. Since $a_j\le L_j+C$, replacing $a_j$
by $M_j$ costs only $O(1)$ in $G$ (equivalently it is a weighted
sum of ordered coordinates). Hence
$$
       H-O(1)\le G(M)\le G(L)=Y+A ,
$$
where the last $A$ is the scalar sum of noncritical terms in §3.
In particular $G(L)-G(M)=O(1)$ for this fixed path.

On a critical interval $(\tau_{l+1},\tau_l)$ of length proportional
to $Y$, the count for $L$ is $R_l$, and
$g(R_l)-g(R_l-1)>0$ because $g_l>0$. Missing even one of the
covered columns thus costs a fixed positive amount per unit
length of this interval. It follows for every $j$ covered by
the first $l$ rows that $a_j\ge\tau_l-O(1)$. For columns newly
covered since the preceding critical prefix, $L_j=\tau_l+O(1)$
because all intervening gaps are noncritical. Thus their supports
are comparable to $e^{-\tau_l}$. Those not covered by the last
critical prefix $K$ have supports comparable to one, since their
$L_j$ are bounded and the vertex lists stay bounded.

The polytope is between the parallelotopes
$|\langle u_j,x-z\rangle|\le c h'_j$ and
$|\langle u_j,x-z\rangle|\le C h'_j$ by §2 of the angular lemma.
For this fixed invertible $B$, shape normalization by $\Phi$
is therefore comparable in scale to division by the largest
support. All critical gaps diverge. Exactly $\ell$ supports
are on the largest scale when $\ell>0$; otherwise those newly
covered between $K'$ and $K$ are on the largest scale. The
parallelotope inclusions after centering and scaling give the
asserted dimension (one may take a subsequence of the bounded
normalized centers). In particular, in the original coordinates
of (3) the quantities $-\langle u_j,x\rangle$ tend uniformly to
zero on $P(t)$ for all columns covered by the first $K$ rows:
each such coordinate is nonnegative, has minimum zero by facet
activity and has vanishing width.

## 6. A positive typical-cell contribution for each leading flag

Fix a leading pattern. Only its prefix through $K$ will be needed.
For each $i\le K$ the new set
$G_i=S_i\setminus\bigcup_{l<i}S_l$ is nonempty. By evenness we may
choose signs of basis directions, each when first encountered, so
that $b_{ij}<0$ for $j\in G_i$. This still gives a positive-probability
event, by randomizing signs independently. Overlaps with earlier
sets impose **no further sign requirement**.

Keep this basis and the first $K$ extra normals. Draw $\ell$ further
normals close to the negatives of the $\ell$ uncovered basis vectors.
This has positive conditional probability for sufficiently small
neighborhoods, since the sampled directions lie almost surely in
the symmetric support. Use the signed integral (3) for $q_*$ with
this fixed basis **without imposing descriptor selection**. This
is the same typical-cell formula by translation, not a count of
candidates ignoring other planes.

In coordinates $y_j=-\langle u_j,x\rangle\ge0$ the first $K$
extra inequalities read
$$
   \sum_{j\in G_i}|b_{ij}|y_j
       \le t_i+\sum_{j\in\bigcup_{l<i}G_l}b_{ij}y_j .
$$
Take $0<t_1<\cdots<t_K\ll1$, all ratios $t_i/t_{i+1}$ small,
and the remaining $\ell$ offsets in $[1,2]$. Scale $y_j$ by
$t_i$ on $G_i$ (write $y_j=t_i y'_j$) and leave residual
coordinates unchanged. After division of inequality $i$ by $t_i$,
the earlier terms are small perturbations, irrespective of signs.
The residual inequalities are close to upper coordinate bounds
on the uncovered coordinates. Thus the system in scaled
coordinates is a small perturbation of a product of orthant
simplices and a residual box, including the unchanged nonnegativity
bounds. It is uniformly bounded and full-dimensional and all $q_*$
facets are active. Indeed these facts hold for the unperturbed
product uniformly on the compact residual offset range. Unbounded
growth under vanishing perturbations would give, by normalizing
a diverging sequence of points, a nonzero recession direction.
Strict interior and relative interior witnesses for every facet
persist, adjusting a point on its own hyperplane slightly while
all other inequalities remain strict. Constants can depend on
the fixed tuple. This proves the assertion for sufficiently close
residual normals and sufficiently small gaps in scale ratios.

In particular $\Phi(P)$ is bounded. The linear map $B^{-1}$ applied
to the scaled box gives an enclosing rotated box with sides at
most a tuple-dependent constant times the corresponding $t_i$
on $G_i$ and one on residual coordinates: enclose the coordinate
box by a diagonal ellipsoid, use singular values and
$\|B^{-1}\|<\infty$. The ordered-side formula of §2 now gives
$$
     S(P)\le C(U)\exp\Big(-\sum_{i=1}^K g_i z_i\Big),\qquad
     z_i=\log(t_{i+1}/t_i),\quad t_{K+1}=1.
$$
Fix all noncritical gaps in $[L,L+1]$ for $L$ sufficiently large.
Let $Y$ range over $[H+C,H+C+1]$ with $C$ sufficiently large,
and $p$ over a fixed positive-measure compact subset of the
open simplex. All critical gaps eventually exceed $L$, and
$S(P)<v$. The same Jacobian as in §3 gives a strictly positive
lower limit after division by $e^{-\lambda H}H^{s-1}$, for
each such tuple. The exact density $D e^{-\Phi(P)}/(q_*!)$ is
bounded below by a positive tuple-dependent constant there.
Fatou's lemma over the positive-probability direction event gives
positive limiting mass at $q_*$. In particular $n_{\min}\le q_*$
for every leading pattern.

The estimates through §4 give (1)'s upper order for each fixed
$q$, in particular for $d+1\le q\le2d$. Applying
[the finite-plane estimate (1)](FINITE.md) to $S^{1/\beta}$
at threshold $v^{1/\beta}$ shows that the sum over $q>Q$ is
$O(e^{-\delta_d Q}e^{-\lambda H}H^{s-1})$. This also controls tails
for bounded tests, so the limits may be summed and normalized.
We have proved (1), joint weak convergence and total variation
convergence of the count marginal.

## 7. Minimality

If $n_{\min}<q_{\max}$ the positive mass just proved precludes
minimality. Suppose $n_{\min}=q_{\max}$. Then every leading
pattern has $q_*=n_{\min}$. Consider a contributing part through
$K$ in (6), extending a shorter list to a full positive-probability
pattern if needed; it already has $s$ critical indices. Let $W$
be the span of the $R_K$ covered basis directions. Those basis
directions and the first $K$ extra normals, **after signing** as
in §6, positively span $W$. Indeed on the new coordinates $G_i$
the signed extras are strictly negative combinations of the
new basis directions modulo the earlier span. Inductively the
positive cone contains the earlier span and fills the next one.
All signs are available in the support.

If $\ell>0$, nonzero projections of the support onto $W^\perp$
can therefore occupy only $\ell$ independent lines. Otherwise
a projected basis and an extra vector off its lines yield a
circuit of rank at least two, which one can sign positively.
Complete with opposite pairs on the other projected basis
directions, obtaining a positive spanning list of size at most
$2\ell-1$. Lift the list and join it to the signed prefix on $W$:
this positively spans the whole space with at most $q_*-1$ normals.
Prescribing planes near a positive spanning list in the support
gives $n_{\min}\le q_*-1$, as in [§4 of the main proof](PROOF.md),
a contradiction.

For almost all remaining parameters, offsets $t_i$ for $i>K$
are nonzero and have no ties when two parallel residual inequalities
are rescaled to the same oriented ray, including comparison with
residual basis bounds of offset zero. In fact these offsets have
an absolutely continuous measure in the integral: the remaining
gaps from $K+1$ through $h$ are noncritical and enter by an invertible
triangular exponential change, followed by fixed nonzero scalings;
the remaining $r_i>1$ are ordinary integration variables.

By §5 the covered basis coordinates tend uniformly to zero, so
a row with zero projection cannot stay active for nonzero offset.
On the residual coordinates each nonzero projected row is parallel
to one of the residual basis forms, since they give $\ell$
independent projected directions. Of two rows with the same
oriented projection after positive rescaling, the one with
larger residual offset eventually cannot give a facet, as the
covered-coordinate terms vanish uniformly. Thus at most $2\ell$
residual inequalities survive, also when $\ell=0$. This gives
$q\le R_K+K+2\ell=q_*$, proving (2).

## 8. Examples

* For volume, $g(r)=r$. Each row and its supporting basis vectors
  form a circuit. If $M$ is the largest circuit rank of positive
  sampling probability then $R_l\le Ml$. Equality requires $l$
  disjoint rank-$M$ supports, equivalent to $l$ direct-sum
  rank-$M$ circuits (omit a vector from each circuit to start a
  basis and complete by further draws). Thus one recovers the
  [volume formula](VOLUME.md).
* In dimension three take a diffuse directional component on a
  plane and a transverse line component, both of positive weight.
  For $V_2$, $g(r)=(r-1)_+$. A plane row covering two basis
  coordinates followed by the line row gives $R_1=2,R_2=3$,
  $\lambda=1,s=2$, since every basis consists of two plane rows
  and the line. Here $n_{\min}=q_{\max}=5$, since in product
  coordinates the planar factor needs at least three facets and
  the line factor two, and §6 realizes five. The small-size
  probability at intensity one is asymptotic to a positive
  constant times $a\log(1/a)$, with a segment shape limit.
