# Oriented flags for small cells, and a full-dimensional shape criterion

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. Statements and scope

Use [the typical Poisson cell model](PROOF.md) in dimension $d\ge2$
with arbitrary even spanning directional probability $\varphi$
and intensity one. Write $F$ for the facet count of the typical
cell $Z$, $m=n_{\min}$ for its least count of positive probability
and $r_0=m-d\ge1$. Write $S$ for a translation-invariant, increasing,
continuous, degree-one homogeneous size positive on the unit ball.
**There is no rotation invariance assumption.** As before a
positive-degree size can be replaced by its degree-one root and
the resulting threshold multiplied by the original intensity.
Put $E_a=\{S(Z)<a\}$ and $p(a)=\Pr(E_a)$.

Use the directions and notation of [the box test](BOXES.md).
For $l=1,\ldots,d$, draw $d+l$ independent directions; require the
first $d$ to form a basis $u_1,\ldots,u_d$. For each extra draw
$v_i$ take its nonzero coordinate set $S_i$ in that basis, and put
$$
 W_0=\{0\},\qquad W_i=\operatorname{span}
         \{u_j:j\in S_1\cup\cdots\cup S_i\},\quad R_i=\dim W_i .
$$
Require strict increases in these dimensions. This gives a random
**oriented flag** $\mathbf W=(W_1,\ldots,W_l)$; its law is taken as
a subprobability by omitting draws failing either requirement.
For a subspace $L$ let $B_L$ be its Euclidean unit ball, including
$B_{\{0\}}=\{0\}$. Define the orthogonal product of balls
$$
 D_{\mathbf W}(t)=\sum_{i=1}^l t_i B_{W_i\cap W_{i-1}^\perp}
                      + B_{W_l^\perp},\qquad
                       0<t_1<\cdots<t_l<1,
$$
using Minkowski addition. Set
$$
 \begin{aligned}
 J_{\mathbf W}(a)&=\int_{0<t_1<\cdots<t_l<1}
         \mathbf1_{\{S(D_{\mathbf W}(t))<a\}}\,dt,\qquad
 q(\mathbf W)=d+l+d-R_l,\\
 J(a)&=\sum_{l=1}^d \mathbb E[J_{\mathbf W}(a)],\\
 J_{\rm bad}(a)&=\sum_{l=1}^d
       \mathbb E[\mathbf1_{\{q(\mathbf W)>m\}}J_{\mathbf W}(a)] .
 \end{aligned}                                                       \tag{1}
$$
All expectations in (1) use the indicated subprobabilities. The
measure on flags is actually countably supported, as proved below.

**Theorem.** For [Bonnet's Q1 and Q2](https://arxiv.org/pdf/1702.01964#page=2),
as $a\downarrow0$,
$$
 \begin{gathered}
     p(a)\asymp J(a),\\
 \Pr(F=m\mid E_a)\longrightarrow1
      \quad\Longleftrightarrow\quad J_{\rm bad}(a)=o(J(a)).          \tag{2}
 \end{gathered}
$$
Moreover the conditional distribution of the shape
$s(Z)=(Z-c(Z))/\Phi(Z)$ converges weakly **in Bonnet's
full-dimensional shape space** if and only if
$$
         J(a)=O(a^{r_0}),\qquad J_{\rm bad}(a)=o(a^{r_0}).           \tag{3}
$$
Here $c$ is a translation-equivariant homogeneous measurable
center and $\Phi(K)=\int h_K\,d\varphi$. In that case there is
total variation convergence to the probability measure
$$
       \frac{\mathbb E[\mathbf1_{\{F=m\}}
                   S(s(Z))^{-r_0}\,\mathbf1_{\{s(Z)\in\cdot\}}]}
            {\mathbb E[\mathbf1_{\{F=m\}}S(s(Z))^{-r_0}]} .         \tag{4}
$$
Condition (3) is **not** necessary for a limit in the larger
Hausdorff space including lower-dimensional bodies. For instance,
the [volume](VOLUME.md) and [intrinsic-volume](INTRINSIC.md)
results include such limits. The full-dimensional part is a direct
use of Bonnet's complementary theorem. The substance of the flag
extension is obtaining uniform domination in (2) despite possibly
infinitely many orientations with very different probabilities.

Section 6 gives the modification for a size not invariant under
translation evaluated with the centroid, or any uniformly central
center. We do not assume arbitrary choices of center preserve size
when the size is not translation invariant.

## 2. Fine and coarse direction decompositions

We need two different decompositions, one countable and one finite.
All subspaces are linear. Ignore null pieces and normalize nonzero
restricted measures when treating them as probability laws.

**Fine decomposition.** The direction law is a countable mixture
of laws carried by subspaces $L$, each giving mass zero to every
proper subspace of its own $L$. Indeed start at dimension one,
then two, and continue to $d$. At step $k$ the residual measure
vanishes on all subspaces of dimension less than $k$. Any two
distinct $k$-subspaces intersect in a residual-null set. Hence
there are at most countably many $k$-subspaces of positive residual
mass: any finite collection has sum of masses at most one. Record
the restriction to each such subspace and remove their union.
The new residual measure vanishes on all $k$-subspaces. At $d$
nothing remains. This proves the assertion, allowing overlap on
null sets at each step.

**Coarse decomposition.** There is also a finite mixture of laws
carried by subspaces $L$, each not carried by any finite union of
proper subspaces of $L$. Start with the full space. If a measure
fails this condition, partition its mass among the finitely many
proper subspaces that carry it, for instance assigning a point to
its first such subspace. Recurse in each piece, with strictly
smaller dimension. The finite branching and bounded depth ensure
termination. Both decompositions may be taken symmetric because
all tests use subspaces.

Fix a label from one decomposition for each of finitely many
independent draws. A multilinear determinant test on a sublist is
called feasible if it is not the zero function on the product of
the assigned subspaces. For any finite collection of feasible
such tests there is simultaneous nonvanishing with probability
one under the fine labels and with positive probability under the
coarse labels. Here is the induction. Fix the samples successively.
For a test not identically zero in the remaining slots, the set
of choices of the next slot making it identically zero in the
later slots is a proper linear subspace, if that slot occurs in
the test, and empty otherwise. This follows by linearity, or by
evaluating on all tuples of basis vectors in the later slots.
Avoid the finite union of these exceptions. At each stage this
has conditional probability one or strictly positive conditional
probability, respectively. Iteration proves the simultaneous
claim.

Apply this to the basis determinant and all determinants replacing
one basis row by an extra row. Fix labels for which an invertible
basis is possible. On simultaneous nonvanishing of all feasible
tests the coordinate sets, denoted $S_i^*$, are fixed and include
the corresponding $S_i$ of **every** tuple of these labels with
invertible basis. Moreover the covered subspaces there are fixed:
$$
 W_i^*=\sum_{j\in S_1^*\cup\cdots\cup S_i^*} L_j,                   \tag{5}
$$
where $L_j$ are the labels of the basis rows. To verify this,
start at any simultaneous nonvanishing tuple. If basis index $j$
is covered, it has a witnessing extra row among the first $i$
with nonzero coefficient at $j$. That row and the other covered
basis vectors span the same covered space even after deleting
$u_j$. Vary $u_j$ in a small relatively open neighborhood in its
linear space $L_j$, holding all other rows fixed. All feasible
determinants remain nonzero by continuity and the others are
identically zero. Normalization of the varied vector is immaterial.
The same witness and unchanged other covered vectors span the
same space throughout this neighborhood. It therefore contains
a relatively open subset of $L_j$, hence all of $L_j$. This
proves (5); the opposite inclusion of the covered vectors in the
sum is automatic.

By the fine decomposition this gives countably many possible
flags almost surely, every realized flag outside a null set having
positive probability. By the coarse decomposition, each such flag
outside another null set is contained componentwise in one of a
**finite** number of chains $(W_i^*)_{i=1}^l$ realized with positive
probability, since $S_i\subset S_i^*$ and (5) holds. These chains
need not be strict. Deleting repeated spaces, equivalently omitting
the extra draws not increasing rank on the simultaneous event,
gives strict flags of positive sampling probability at their
shortened lengths. In all uses for a fixed finite tuple one may
impose the almost-sure conclusions on every ordered sublist and
basis choice, by a finite union of null sets.

## 3. Containment and individual flag estimates

Use the definition of $D$ also for chains with repeats. If
$W_i\subset W_i^*$ at every index, then
$$
             D_{\mathbf W^*}(t)\subset\sqrt{d+1}\,D_{\mathbf W}(t).
                                                                         \tag{6}
$$
Indeed, for a point on the left, the projection onto $W_i$ has
norm at most that of its projection onto $W_i^*$, at most
$\sqrt i\,t_i$; the whole norm is at most $\sqrt{l+1}$.
Project onto each orthogonal increment on the right. If
$\mathbf T$ is the strict compression of $\mathbf W^*$, then
(6), monotonicity and dropping the redundant variables of
integration give
$$
             J_{\mathbf W}(a)\le J_{\mathbf T}(\sqrt{d+1}\,a).
                                                                         \tag{7}
$$
A deleted variable has available length at most one. In particular
there is no dependence here on angles between successive subspaces.

For each fixed positive-probability strict flag and $C>0$ we have
$$
     m\le q(\mathbf W)\le2d,\qquad
     J_{\mathbf W}(Ca)\le C_{\mathbf W,C}
                       \Pr(E_a,F=q(\mathbf W)).                     \tag{8}
$$
Take the event giving this exact flag, restricting further to a
fixed coordinate pattern of positive probability. Use the signed
basis construction in [§2 of the box test](BOXES.md), which
preserves the subspaces under all sign choices. Here are the
orientation details. On the first occurrence of a basis index,
make its coefficient in that extra row negative by signing the
basis vector. Complete by $d-R_l$ normals near the negatives of
the uncovered basis vectors. Use positive offsets
$\eta\epsilon^{l+1-i}t_i$ for the flag rows and offsets in
$[\eta,2\eta]$ for the completion, with the basis offsets set
to zero by translation. As proved there, the new-coordinate
simplex constraints and the residual box have persistent strict
witnesses for all facets when $\epsilon$ is sufficiently small,
uniformly in $t$. The resulting polytope satisfies
$$
   |\langle u_j,x\rangle|\le C_1\eta t_i
      \quad\text{for }j\in S_1\cup\cdots\cup S_i,
   \qquad |x|\le C_2\eta .
$$
On a positive-probability subevent the basis has smallest singular
value bounded below. Every submatrix of its rows has the same
lower bound on its least row singular value, by restricting the
Gram matrix. Thus $|\operatorname{proj}_{W_i}x|\le C_3\eta t_i$.
The polytope is contained in $C_4\eta D_{\mathbf W}(t)$ in the
**specified orientation**. Choose $\eta$ sufficiently small for
$S(P)<a$ whenever $S(D_{\mathbf W}(t))<Ca$. All constants can
be fixed on a positive-probability subevent by also bounding the
nonzero new coefficients away from zero. As in the box test the
offset Jacobian and the exact typical-cell density are bounded
below there. This proves (8).

Crucially, the right side of the second inequality in (8) can be
replaced by $C'_C p(a)$ with a **uniform constant for almost every
flag**, without requiring such uniformity for a given facet count:
use (7) and (8) only for the finitely many strict coarse templates.
Thus
$$
                     J_{\mathbf W}(Ca)\le C'_C p(a)                 \tag{9}
$$
even if the probability of the individual flag is arbitrarily small.

## 4. The upper bound and minimality

We make precise the adaptations to [§§3–6 of the box test](BOXES.md).
By [the finite-plane theorem](FINITE.md), it suffices for upper
bounds to use $d+1\le q\le2d$. The total doubling bound
$p(Ta)\le C_d T^d p(a)$ for $T\ge1$ derived in §3 there holds
unchanged by translation invariance and homogeneity. For the
signed-offset charts write the extra offsets as fixed signed
multiples of $r_i=|s_i|/W_i^{\rm wt}$ using the weights of the
[angular lemma](ANGULAR.md); the superscript distinguishes
weights from subspaces. Order the $r_i$ increasingly. On each
fixed tuple and part the density is bounded by $C e^{-c\sum r_i}$.

Discard $r_i>1$ and rows without new coordinates. The lemma gives
a parallelotope about the vertex average inside the cell with
constraints
$$
           |\langle u_j,x\rangle|\le c w_j,\qquad
              w_j=\min(1,\min_{i:j\in S_i}r_i),
$$
in coordinates translated to that average. For each basis vector
first encountered at retained level $i$, it lies in the space
$W_i$ of that retained flag and $w_j=t_i$, the corresponding
retained $r$. Every point of $D_{\mathbf W}(t)$ projects onto
$W_i$ with norm at most $\sqrt i\,t_i$; the remaining coordinates
are bounded by the whole norm $\sqrt{d+1}$. Hence the polytope
contains a translate of $c' D_{\mathbf W}(t)$. The empty flag
is impossible at small $a$, since it gives a fixed ball. This
reasoning applies also after deletion of a row whenever the same
parallelotope bound for the reduced list is known, and when the
uncovered widths have a different fixed positive lower bound.

Integration in the discarded variables gives an upper bound by
a constant times the sum of $J_{\mathbf W}(Ca)$ for the possible
retained sublists. By (7) this sum is bounded by a constant times
$J(C'a)$ since the finitely many templates each have positive
sampling probability in (1). Use total doubling at a smaller
threshold to get $p(a)\lesssim J(a)$. The converse follows from
(9). If Q1 holds, (8) shows $J_{\mathbf W}(a)=o(p(a))$ for each
positive-probability bad flag. Bound (9) permits dominated
convergence, proving necessity in (2). Conversely if
$J_{\rm bad}(a)=o(J(a))$, then for each such fixed bad flag
and each fixed $C>0$,
$$
                  J_{\mathbf W}(Ca)=o(p(a))                         \tag{10}
$$
by its positive sampling probability, (2)'s comparison and
total doubling.

For clarity, the compactness argument for sufficiency now works
as follows. Failure of Q1 gives along a sequence a fixed
$m<q\le2d$ with mass comparable to $p(a)$. Choose a fixed part
of the signed chart (descriptor, signs, order), truncate $r$ to
a sufficiently large cube using half the exponential decay, then
choose a fixed generic tuple with positive normalized limsup.
This uses reverse Fatou with the uniform bound (9), just as in
§4 of the box test. Take a nonzero weak limit of the normalized
measures on this cube. On a positive-mass stratum the first $l$
variables are zero and the remaining ones are above $c_1>0$,
allowing no remaining variables. At least one variable must
vanish by the inscribed ball bound. For the region with those
first variables below $\delta<c_1$ and residual variables in
a relatively open set $O$ above $c_1$, its normalized mass is at
most
$$
        C_{c_1}\delta^b\,\frac{J_{\mathbf W}(C_{c_1}a)}{p(a)}
                                            \operatorname{Leb}(O),
$$
where $b$ prefix rows bring no new coordinate and $\mathbf W$
keeps only the strict increases. This is the same bound as (10)
of the box test, by the oriented parallelotope inclusion above.
Thus (9), (10) and the open-set inequality force $b=0$,
$q(\mathbf W)=m$, and absolute continuity of the limiting residual
coordinates on the stratum.

The stronger support estimate of the angular lemma permits
deletion of row $i\le l$ when its support at the vertex average
is at least $\rho>0$, changing the inscribed parallelotope
constant by a factor depending on the fixed tuple and $\rho$.
The previous bound applied after deletion and (9) show that the
normalized mass with this support exception and $r_i<\delta$
is $O_{U,\rho}(\delta)$. As in §5 of the box test take a point
in the support of the restricted stratum measure with no ties
of normalized residual offsets, then approximate it by valid
configurations with all prefix supports tending to zero. This
is possible by taking shrinking neighborhoods, choosing $\rho$
small and then $\delta$ so the exceptional mass is less than
half the stratum mass of the neighborhood. The covered basis
coordinates now vanish uniformly by determinant maximality and
the vertex-average width bound.

Finally the projection argument of §6 of the box test is purely
geometric. The signed prefix positively spans $W_l$, so
$q(\mathbf W)=m$ forces nonzero support projections in
$W_l^\perp$ to occupy only $d-R_l$ independent lines. Otherwise
a circuit of rank at least two in the quotient, signed positively
and completed by opposite pairs, would reduce the positive
spanning count. In the actual sequence at most one residual facet
per oriented projected ray survives by the absence of ties, and
a zero projection cannot survive. Thus $q\le q(\mathbf W)=m$,
a contradiction. This proves (2).

## 5. Shape in the space of full-dimensional bodies

Here the elementary criterion does not itself require flags.
Let $S_0$ be the size evaluated on centered shapes and assume
it is positive and continuous there. In particular one may take
$S_0=S$ in the setting above. The event is
$\{\Phi(Z)S_0(s(Z))<a\}$. By
[Bonnet's complementary theorem, Theorem 2.1](https://arxiv.org/pdf/1702.01964#page=7),
conditionally on $F=q$ the content $\Phi(Z)$ is independent of
the shape and has Gamma law with shape $q-d$ and rate one.
Consequently, for any nonnegative bounded shape test $g$,
$$
 \frac{\mathbb E[g(s(Z))\mathbf1_{E_a,F=m}]}{a^{r_0}}
 \ \uparrow\
 \frac{\mathbb E[g(s(Z))\mathbf1_{\{F=m\}}S_0(s(Z))^{-r_0}]}{r_0!}
                     \qquad(a\downarrow0).                           \tag{11}
$$
This follows by substituting $x=at$ in the Gamma integral and
using monotone convergence; compare Bonnet's Lemma 3.2. In
particular $p(a)\gtrsim a^{r_0}$.

If the conditional shapes converge weakly to a probability in
the full-dimensional space, then for any $\delta>0$ there is
$\epsilon>0$ such that the open set $S_0>\epsilon$ has limiting
probability greater than $1-\delta$. The lower limit of its
conditional probability is at least this large. On that set
$E_a$ requires $\Phi(Z)<a/\epsilon$, of probability
$O_\epsilon(a^{r_0})$, and $O_\epsilon(a^{r_0+1})$ jointly with
$F>m$ by stochastic ordering of the integer Gamma laws.
Taking first $\delta<1/2$ forces $p(a)=O(a^{r_0})$. The second
bound and $p(a)\gtrsim a^{r_0}$ then give Q1 by letting
$\delta\downarrow0$. In particular the inverse moment in (11)
for $g=1$ is finite.

Conversely Q1 and finiteness of this moment give the probability
limit (4) with $S_0$ in place of $S$. Indeed (11) gives total
variation convergence of the rescaled minimal-count measures
since the differences from their finite limit are nonnegative
with mass tending to zero. The nonminimal term is negligible by
Q1. This proves the full-dimensional criterion
$$
       \text{weak convergence}\quad\Longleftrightarrow\quad
               \text{Q1 holds and }p(a)=O(a^{r_0}),
$$
and hence (3) by (2). Nothing here precludes escape toward the
boundary when this condition fails.

## 6. Size evaluated with a specified center

The definitions of [Bonnet, §2](https://arxiv.org/pdf/1702.01964#page=5)
describe a homogeneous monotone size and separately a center
function. To state precisely what transfers if the size is **not**
translation invariant, let $S_0$ be such a continuous degree-one
size positive on the unit ball, and evaluate it on $K-c(K)$.
Suppose the chosen equivariant homogeneous measurable center
satisfies, for a fixed $\eta>0$,
$$
             \eta(K-K)\subset K-c(K)\subset K-K.                    \tag{12}
$$
For the volume centroid take $\eta=2^{-d-1}$: in each unit
direction, the half-size copy of $K$ based at a minimizing
support point occupies a fraction $2^{-d}$ of the volume
and has all projections at least half the width below the
maximum. Averaging bounds the support relative to the centroid
below by $2^{-d-1}$ times that width. The upper inclusion follows
from the centroid lying in $K$.

Use the translation-invariant size $S(K)=S_0(K-K)$ in (1).
By (12),
$$
          \eta S(K)\le S_0(K-c(K))\le S(K).
$$
Thus both total and nonminimal event probabilities for the
centered size are sandwiched by those for $S$ at thresholds $a$
and $a/\eta$. Total doubling for $S$ shows their total
probabilities are comparable, and Q1 holds for one if and only
if it holds for the other. In particular (2) and (3) apply with
the flags for $S$; the actual limiting distribution in (4) uses
$S_0$ evaluated on the actual centered shapes, by §5, not the
comparison size on difference bodies. No such replacement is
asserted for an unrestricted center and a position-dependent size.
