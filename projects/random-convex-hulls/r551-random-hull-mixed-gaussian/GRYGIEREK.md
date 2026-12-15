# Covariance limits and exact rank for intrinsic volumes and face counts of smooth Poisson polytopes

Research manuscript. The covariance and rank proof has been read independently; this is not peer review or Lean formalization.

## 1. Problem and statement

Take a fixed convex body $K\subset\mathbb R^d$, $d\ge2$, with $C^2$
boundary and everywhere positive Gauss curvature. Let $P_n$ be the hull
of a Poisson process of intensity $n\,dx$ on $K$. No unit-volume
normalization is needed. Write
$$
 a=n^{-1/(d+1)},\qquad M=a^{-(d-1)},\qquad r=\lfloor d/2\rfloor,
$$
$$
 Y_n=(nV_1(P_n),\ldots,nV_d(P_n),f_0(P_n),\ldots,f_{d-1}(P_n)).
$$
Here $V_j$ are Euclidean intrinsic volumes in Steiner normalization,
and $f_j$ counts $j$-faces. For the finite-intensity statement, use
zero for all coordinates of the empty hull, and include a nonempty
lower-dimensional hull itself among its faces. Denote by $Y_n^*$ the
reduction retaining just the first $r$ face coordinates and all
intrinsic volumes.

**Theorem.** There is a matrix $\Gamma_K$ given by the convergent integral
(8) below such that
$$
 M^{-1}\operatorname{Cov}Y_n\longrightarrow\Gamma_K,\qquad
 \operatorname{rank}\Gamma_K=d+r .
 \tag{1}
$$
The principal block on $Y_n^*$ is positive definite. The correlation
matrix of $Y_n$ therefore has a fixed limit of the same rank.
There is a quantitative modulus bound (9), in particular an error
$O_K(n^{-\beta/(2(d+1))}(1+\log n)^{C_d})$ for $C^{2,\beta}$ boundary,
$0<\beta\le1$. We claim no universal algebraic rate under $C^2$ alone.

At every positive finite Poisson intensity the unconditional covariance
has rank **$2d$** under the stated face convention, not $d+r$. Conditional
on full dimension it has rank exactly $d+r$. The distinction disappears
in (1), since the excluded event is exponentially rare. These conclusions
answer the correlation-limit and rank questions in
[Grygierek, after Theorem 1.4 (2019), p. 4](https://arxiv.org/pdf/1904.00881#page=4),
also [published after Theorem 3](https://doi.org/10.1007/s10959-020-00985-3).
The positive coordinate rescalings by $n$ do not change correlations.
This paper establishes covariance convergence and rank. It does not claim a new normal-approximation bound for the full intrinsic-volume vector.

**Scope.** The problem here is the joint law for *all* $V_j$ and the
face numbers, not just the ordinary volume or a diagonal variance.
[Bárány–Fodor–Vígh](https://arxiv.org/abs/0906.0309) treat the orders of
individual intrinsic-volume variances in smooth bodies;
[Calka–Yukich](https://arxiv.org/abs/1206.4975) give smooth face variance
asymptotics. [R285](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md)
already treats the ordinary-volume/face block, even for nonsmooth $K$
at its stated scaling. The shared-process covariance identity is also
used there. The changes here are the exact slope rescaling of Kubota
projections, a joint limit integral with modulus control, and a lower
bound in every nontrivial direction, not just on the diagonal. The proof of (1) does not use a normal-approximation theorem, R191, or the R285 technical companion. A targeted prior-art search is not a priority certificate.

## 2. The finite-rank issue

A full-dimensional sample hull is almost surely simplicial. The
Dehn–Sommerville equations express its face vector affinely in the
first $r$ entries with a fixed coefficient matrix. Indeed the $h$-vector
is symmetric and the first $r$ nonconstant entries are an invertible
triangular affine transform of those $r$ face numbers.

For the unconditional process, an affine relation among the coordinates
has constant zero by the empty event. On the event of $d+1$ points,
the hull is a simplex. An almost sure relation holds on every interior
simplex by positive sample density and continuity there. Scale a fixed
small simplex by a varying factor. Homogeneity of $V_j$ of degree $j$
forces each intrinsic-volume coefficient to vanish by a polynomial
identity. The events of $k=1,\ldots,d$ points now yield the rows
$(\binom{k}{j+1})_{0\le j<d}$, a unitriangular matrix, so every face
coefficient vanishes. This proves the finite rank. With a convention
counting only proper faces of deficient hulls, use $k=2,\ldots,d+1$
instead: the corresponding rows have last nonzero entry
$\binom{k}{k-1}=k$ and are again independent.

Conditional on full dimension, scaling simplexes still eliminates all
intrinsic-volume coefficients. The cyclic polytopes on $d+1+k$ vertices
for $k=0,\ldots,r$ have first $r$ face counts
$(\binom{d+1+k}{j+1})_{0\le j<r}$, by neighborliness. Indeed the polynomial
with prescribed double roots on up to $r$ moment-curve parameters exposes
the desired subset. These types have positive probability by general
position, stability and rescaling inside $K$. Their successive differences
are the columns $(\binom{d+k}{j})_{0\le j<r}$, $1\le k\le r$, with
determinant one by the Vandermonde formula on consecutive nodes divided
by $\prod_{j=0}^{r-1}j!$. Thus the lower rank bound matches
Dehn–Sommerville. This finite-intensity argument alone says nothing
about rank after passage to the limit.

## 3. Local coordinates and guards

Constants may now depend on the fixed $K$ and $d$. At $p\in\partial K$
take orthonormal coordinates with last axis the inward normal $\nu_p$,
and use
$$
 x=p+a u+a^2 z\nu_p,\qquad u\in H=T_p\partial K
$$
where $H$ denotes the linear tangent space. This maps the Poisson process
to a unit intensity process in a domain $D_{p,a}$, since $na^{d+1}=1$.
The limiting domain is
$$
 D_{p,0}=\{(u,z): z\ge \tfrac12\langle B_pu,u\rangle\},
$$
where $B_p$ is the positive second fundamental form in graph coordinates.
In local frames these choices can be made measurably. All the domains
satisfy $z\ge c|u|^2$: use uniform positive curvature in a neighborhood
of $p$ and strict convexity and compactness away from the diagonal.
Write $Q_R=\{|u|\le R,\ 0\le z\le R^2\}$. For $aR$ small, Taylor expansion
of the boundary graphs gives, uniformly in $p$,
$$
 |(D_{p,a}\triangle D_{p,0})\cap Q_R|
 \le C R^{d+1}\omega(aR),
 \tag{2}
$$
where $\omega$ is a common nondecreasing modulus for the second
derivatives of the tangent graphs. Such charts have a common radius
by compactness. The vertical graph difference is bounded by
$C|u|^2\omega(a|u|)$ in the scaled coordinates.

Consider insertion of $x_s=(0,s)$, $0\le s\le R^2$, with $R\ge1$
and $aR\le c_0$ for a sufficiently small fixed $c_0$. In the chart take
$d$ boxes with horizontal centers the vertices of a regular simplex of
circumradius $R$ about zero, horizontal radii $\delta R$ and vertical
range $[A R^2,(A+1)R^2]$. Add one more box centered horizontally at zero
at heights $[(A+2)R^2,(A+3)R^2]$. Choose $\delta$ small, $A$ large,
then $c_0$ small. All boxes are disjoint and lie inside both domains by
the uniform upper quadratic graph bound. The probability that any box
lacks a point is at most $C e^{-c R^{d+1}}$. If every box is hit, call
this the guard event. The restricted hull then has full dimension almost
surely.

Any closed halfspace containing $x_s$ and with no guard point strictly
inside must, on this event, have form
$$
 z\le w\cdot u+b,\qquad |w|\le C R,\qquad s\le b\le C R^2.
 \tag{3}
$$
Indeed the horizontal projections of the first $d$ guards have a hull
containing the ball of radius $cR$ about zero. The vertical coefficient
in an inequality defining the halfspace as a superlevel set must be
strictly negative, since all guards are deeper than $s$. Normalize it
to $-1$ and evaluate on the guard maximizing $w\cdot u$. This proves
(3). Since $z\ge c|u|^2$, such a halfspace meets the domain only in
$Q_{C_1R}$ for a fixed $C_1$ large enough also to include the boxes.

**Localization.** On this event the entire add-one change of $Y_n$ can
be computed using only points in $Q_{C_1R}$. For face counts, the visible
facets of the old hull are exactly those of the restricted hull visible
from $x_s$: their empty exterior halfspaces contain $x_s$ and hence meet
the domain only in that box. The visible list determines the change.
The horizon ridges are the ridges of this list appearing just once;
the new facets are their joins to $x_s$. A proper old face in a visible
facet persists exactly when it is contained in a horizon ridge. Indeed
if an incident nonvisible facet exists, the incident facets connect by
ridge adjacency through that face (equivalently use the connected graph
of its polar face); crossing between the two types gives a horizon ridge.
If all incident facets are visible, no supporting normal exposing that
face can retain it, by the normal-cone description. For a visible facet
itself the loss is immediate. These statements apply in general position,
which holds almost surely for each fixed insertion point.

For any linear projection to a $j$-space, a visible facet of the old
projected hull has a supporting halfspace whose pullback contains $x_s$
and no old point strictly inside. This applies to the restricted and
global hulls, so their visible projected facets agree, including all
points on the supporting planes, by (3). The gain in projected volume is
the sum of the pyramid volumes from the projected point over those
facets, zero if the point is inside. Thus the projected gains also agree.
This argument includes $j=1$ with endpoints as facets. In particular
the integral in Kubota's formula localizes **before** taking its limit.

## 4. Exact slope formula

[Kubota's formula in Grygierek, (11)](https://arxiv.org/pdf/1904.00881#page=7)
expresses $V_j$ as a positive dimensional multiple of average projected
$j$-volume. Almost every $j$-plane $L$ has the form
$$
 L=F\oplus\operatorname{span}\{(b,1)\},\qquad
 F\in G(H,j-1),\quad b\in E=H\cap F^\perp .
$$
Haar probability on $L$ is a dimensional constant times
$(1+|b|^2)^{-d/2}\,db\,dF$, with $dF$ Haar probability. Indeed the
squared projection length of the vertical unit vector is
$1/(1+|b|^2)$, distributed as $\operatorname{Beta}(j/2,(d-j)/2)$
by the normalized Gaussian representation of a uniform direction.
Rotational invariance in $H$ fixes the conditional flag distribution.
For $j=d$ use the singleton $F=H,b=0$ with unit mass.

For a finite local sample $\mathcal X$ define
$\Delta_j(F,q;\mathcal X,s)$ as the increase in $j$-volume of its hull
after adding $x_s$, both viewed under the linear map
$$
 \pi_{F,q}(u,z)=(P_Fu,z+q\cdot u),\qquad q\in E .
$$
At $b=aq$, the true projected coordinates, up to translation, are
$(aP_F u,a^2(z+q\cdot u)/\sqrt{1+a^2|q|^2})$. Multiplying the volume
factor $a^{j+1}$ by the slope Jacobian $a^{d-j}$ and $n$ cancels all
powers of $a$. Hence the exact insertion increment of $nV_j$ on the
guard event, using only the restricted sample, equals
$$
 c_{dj}\int_{G(H,j-1)}\int_E
 \Delta_j(F,q;\mathcal X,s)
 (1+a^2|q|^2)^{-(d+1)/2}\,dq\,dF .
 \tag{4}
$$
Here $c_{dj}$ is the Kubota constant times the normalizing constant of
the slope density, and $c_{dd}=1$. Nonzero gain requires a separating
functional in the projected coordinates. Its pullback has form (3), so
$w$ has $E$-component $-q$, hence $|q|\le C R$. On this range the
projected sample is bounded by $C R$ horizontally and $C R^2$ vertically,
so $\Delta_j\lesssim R^{j+1}$. Thus (4) is $O(R^{d+1})$ for every $j$,
and changing its weight factor to one costs at most $C a^2 R^{d+3}$.
The support bound is essential: unrestricted integration of separate
projected volumes after dropping the weight would be invalid.

## 5. A convergent formula for the covariance

Let $I_{p,a}(s)$ denote the insertion vector of $Y_n$ in the chart.
For $a=0$ define $I_{p,0}(s)$ using the process on $D_{p,0}$, the
face changes of Section 3, and (4) with weight one. More precisely take
the finite box on the first successful dyadic guard scale
$R\ge\max(1,\sqrt s)$. One exists almost surely. The result is independent
of enlarging the box because the same guards work for every extension
inside the domain.

For some small fixed $\rho>0$ and any fixed $k\ge1$,
$$
 \mathbb E|I_{p,a}(s)|^k\le C_k e^{-c_k s^{(d+1)/2}},
 \qquad 0\le s\le \rho/a^2 ,
 \tag{5}
$$
with no upper cutoff for $a=0$. We give details to justify uniform
integrability. On successful scale $R$ all face changes are bounded
by $C(1+N_R)^d$, where $N_R$ counts points in $Q_{C_1R}$ and has mean
at most $C R^{d+1}$; (4) bounds the continuous coordinates. For later
dyadic scales multiply the polynomial moment bound by the square root
of the preceding guard failure probability using Cauchy–Schwarz.
For the first scale and large $s$ we need an additional observation:
$x_s$ is interior to the hull except with probability
$O(e^{-c s^{(d+1)/2}})$. Indeed rescale by $(\sqrt{s},s)$ and put small
disjoint boxes around the vertices of a full-dimensional simplex enclosing
$(0,1)$ strictly inside $\{z>C|u|^2\}$, using the uniform upper quadratic
graph bound and decreasing $\rho$ if necessary. Hitting every box suffices.
On this interior event the insertion increment is zero. This supplies the
same exponential factor on the first scale. In the finite model the last
available dyadic scale is comparable to $1/a$; choose $\rho$ small enough
that a scale is always available. If the last guard fails, the global
bound $C(n+(1+N)^d)$ with $N$ the total Poisson count and the exponential
failure probability give an exponentially small remainder. This proves
(5), including uniformity in $p$. At points at least $\rho$ from the
boundary the same interior-simplex argument in a fixed ball gives
exponentially small add-one moments.

For $u\in[0,1]$ take two coupled samples with a shared process of fraction
$u$ of the intensity and independent private processes of fraction
$1-u$, using superscripts $1,2$. For a square-integrable functional with
the polynomial growth here, the Poisson covariance identity reads
$$
 \operatorname{Cov}Y_n=
 n\int_K\int_0^1
 \mathbb E[D_xY_n^1\otimes D_xY_n^2]\,du\,dx .
 \tag{6}
$$
Indeed differentiate the expected outer product in the common fraction.
The derivative of the shared Poisson process contributes insertion in
both copies; the derivatives of the private processes subtract the two
one-sided terms, leaving the product of increments. Endpoints give the
second moment and the product of means. Differentiation follows directly
from the finite-volume Poisson series and the polynomial growth.

Write $G_{p,a}(s,u)=\mathbb E[I_{p,a}^1(s)\otimes I_{p,a}^2(s)]$.
For $0\le s\le R^2$, $R\ge1$, $aR$ sufficiently small, couple the three
Poisson sources in the two chart domains by restriction of common
ambient processes. On the guard event in both copies, equality of the
point sets in $Q_{C_1R}$ implies equal face changes and errors at most
$C a^2 R^{d+3}$ in continuous coordinates by (4). By (2) the mismatch
probability is at most $C R^{d+1}\omega(C_1aR)$. With (5) for fourth
moments and Cauchy–Schwarz we obtain
$$
 \|G_{p,a}(s,u)-G_{p,0}(s,u)\|
 \lesssim e^{-c R^{d+1}}+
 R^{C_d}\big(a^2+\sqrt{\omega(C_1aR)}\big).
 \tag{7}
$$
This is uniform in $u,p$; take $aR\le\sqrt\rho$ as well.

In a fixed inner tubular neighborhood of $\partial K$ we have normal
coordinates $p+a^2s\nu_p$ with Jacobian $a^2(1+O(a^2s))$. Such a
neighborhood exists by the compact $C^2$ tubular-neighborhood theorem.
Since $na^2/M=1$, (5)–(7) give (1) with
$$
 \Gamma_K=\int_{\partial K}\int_0^\infty\int_0^1
 G_{p,0}(s,u)\,du\,ds\,dS(p).
 \tag{8}
$$
More explicitly, integrate (7) up to $s=R^2$, use (5) for the tails and
the Jacobian error, and apply the exponential interior bound outside
the tube. This gives
$$
 \|M^{-1}\operatorname{Cov}Y_n-\Gamma_K\|
 \le C\left(e^{-c R^{d+1}}+
 R^{C_d}\big(a^2+\sqrt{\omega(C_1aR)}\big)\right).
 \tag{9}
$$
Take first $a\to0$ and then $R\to\infty$ for convergence. For a
$\beta$-Hölder modulus take $R$ a sufficiently large constant times
$(\log n)^{1/(d+1)}$. Once the positive diagonal is established below,
the same error bound up to constants applies to correlations.

## 6. Positive definiteness of the reduced limit

We construct many independently variable patches. Choose boundary points
separated by $C a$ with a sufficiently large fixed $C$, maximal for this
property. There are $\asymp a^{-(d-1)}=M$ points, by the elementary
area comparison for small balls on a compact $C^2$ hypersurface. In each
chart take $A=\{z\le4\}\cap D_{p,a}$. These caps are disjoint for the
chosen separation since $z\ge c|u|^2$ and their physical diameters are
$O(a)$. Each has bounded coordinate volume, hence bounded expected count.

For a local description put $v=2-z$, so that positive $v$ points outward
from the nominal wall. Choose a fixed small regular horizontal
$(d-1)$-simplex $W$ about zero in the plane $v=0$ given by $d$ wall
vertices. Small wall boxes around these vertices and a small open cylinder
$B$ above the wall with closure in $0<v<\epsilon$, $|u|<\epsilon$ can
be taken strictly inside every such cap by the common quadratic bounds.
We specify the hidden configurations in $B$ below, then shrink the wall
boxes so the perturbed wall $W'$ stays strictly below $B$.

A point outside $A$ has $v<-2$ and $|u|\le C|v|$. Every segment from
such a point to a point of $B$ therefore crosses the relative interior of
$W'$: at the plane $v=0$ the crossing is within $(1+C)\epsilon$ of
zero, and a wall plane $v=l(u)$ with sufficiently small affine
coefficients satisfies $v-l(u)\le-c|v|$ on the far side, so the same
bound holds with an enlarged constant. Choose $\epsilon$ small compared
with the wall inradius. Call a site active when the cap contains one
sample point per wall box, $r+1$ in $B$, and no others. This has probability
bounded below, independently over caps. Except with probability
$O(e^{-c M})$ at least $cM$ sites are active, by the exponential
binomial tail estimate.

Reveal everything but the locations of the $r+1$ hidden points of each
active site; these are independent uniform samples in $B$ conditionally.
When there are at least two active sites, delete the hidden points and
reinsert one group at a time. The old hull lies on the inward side of
its active wall facet. The new hull is its union with the patch $Q$
spanned by the wall and that group's points; the intersection is the
wall. For rigor, the segment-crossing condition for all vertex pairs
extends to convex combinations: the crossing point for arbitrary endpoints
on opposite sides is a convex combination of pairwise crossings with
weights proportional to the endpoint barycentric weights multiplied
together and then by the sum of the two perpendicular distances to the
wall. This shows that no other region is added. In general position
the two simplicial boundaries glue along the wall and lose both copies
of the gluing facet. Thus the reduced face increments are
$( f_j(Q)-\binom{d}{j+1})_{0\le j<r}$. By the valuation property the
continuous increments are
$$
 n(V_j(Q_{\rm phys})-V_j(W'_{\rm phys})),\qquad 1\le j\le d.
 \tag{10}
$$
All are independent across active sites after conditioning. This
argument does not require a joint CLT.

For a nominal wall and one top vertex $(0,h)$ take a simplex patch;
put all extra points strictly inside it near that vertex. Its limiting
continuous increment vector as $a\downarrow0$ is
$$
 (b_j h^{d-j+1})_{j=1}^d,\qquad b_j>0.
 \tag{11}
$$
Here and below use the outward vertical coordinate in (4), which
changes neither the Haar law nor the norm of the slope. In (4) replace
the projected gain by the projected difference of patch and wall.
The formula is exact for (10) by Kubota. The gain has bounded slope
support: any nonzero gain requires a projected hidden point strictly
separated from the projected wall. The lifted normal must point upward
since the top lies above the affine wall over the interior of its
horizontal simplex. After normalizing the vertical coefficient to one,
the horizontal part is bounded by the height divided by the horizontal
distance to the wall boundary plus the norm of the wall tilt, hence so
is its $E$-component. This holds uniformly in a neighborhood of each
configuration below. At the nominal wall change variables $q=h q'$:
the projected height is multiplied by $h$ and $dq$ supplies $h^{d-j}$.
This proves the powers in (11) by bounded convergence as $a\downarrow0$.
At $q'=0$ the wall projects onto a full $(j-1)$-dimensional base and
the apex has unit projected height. By continuity the integral is
strictly positive, including $j=1$ and the singleton slope for $j=d$.

Use $d+1$ distinct positive small heights in this construction. The
vectors in (11) are affinely independent by Vandermonde, while the
face increments are unchanged. To span the remaining directions add
the cyclic patches of Section 2 with $k=1,\ldots,r$. Affinely place a
chosen facet at $W$ with other vertices above; the projective map
$(u,v)\mapsto(u/(1+Tv),v/(1+Tv))$ fixes $W$ and for large $T$ moves all
other vertices arbitrarily close to zero with positive height, preserving
the combinatorial type. Fill any spare hidden positions with interior
points near an upper vertex. A single cylinder $B$ as above can contain
all these finitely many configurations. The count increments including
the simplex case are
$$
 A_k=\left(\binom{d+1+k}{j+1}-\binom d{j+1}\right)_{0\le j<r},
 \qquad 0\le k\le r .
 \tag{12}
$$
The successive differences form the unimodular basis of Section 2,
so the resulting $d+r+1$ prototype increment vectors are affinely
independent, whatever the continuous gains of the cyclic patches.

All prototype neighborhoods have positive probability bounded below.
Indeed their face types are stable under small perturbations by strict
facet inequalities and general position of the vertices; fillers are
strictly interior. The gain integrals are continuous in the vertices
and in $a$ down to zero by their common bounded slope support. Shrink
the wall boxes and the hidden neighborhoods and then take $a$ sufficiently
small. The covariance at each active site is bounded below by $cI$,
uniformly in its revealed data. To see this, project on any unit vector:
some two prototype values differ by a fixed positive amount uniformly
in the direction by compactness; their two neighborhoods retain half
that gap. Apply the independent-copy formula for variance. Conditional
variance and the active-site count prove
$\operatorname{Cov}Y_n^*\succeq c M I$. The reduced limiting block is
therefore positive definite.

On the event of full dimension, the full face vector is the affine
Dehn–Sommerville extension of the reduced one, and each full face
coordinate is nonconstant as a function of the reduced vector. For the
latter assertion, stacking one vertex beyond a simplex facet replaces
one facet by $d$ and supplies new proper faces of every lower dimension,
without losing any proper subface of the old facet. The exceptional
Poisson event has probability $e^{-n|K|}\sum_{k=0}^d(n|K|)^k/k!$,
so its effect after scaling is negligible by polynomial moment bounds.
This gives exactly the stated rank and positive full diagonal in (1).

## Further source distinctions

[Calka, Schreiber and Yukich, Theorems 7.2–7.3](https://arxiv.org/pdf/0912.4339#page=53) give ball-case variance limits for individual intrinsic volumes and face counts, and develop the local paraboloid score framework. We do not claim novelty for those variance limits. [Schulte and Trapp, Theorems 4.1 and 4.4 in the preprint (4.1 and 4.5 in print)](https://arxiv.org/pdf/2212.11896#page=30) prove two-coordinate covariance nondegeneracy and normal approximation for two $L^p$ surface areas in the ball, including ordinary volume and surface area. [Schulte and Yukich, Theorem 4.1 Remark (iv)](https://www.lehigh.edu/~jey0/AAP1822.pdf#page=24) identify the smooth-hull joint limit as an application of a multivariate framework and note that convergence of covariances requires separate work. Distinguish the fixed-body ordinary-volume/face submatrix in R285, already available for both sampling models, from the full smooth Poisson matrix and rank assertion here. This note makes no assertion for nonsmooth intrinsic volumes or for a general fixed-count analogue.
