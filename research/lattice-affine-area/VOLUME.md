# Volume constants for convex lattice polytopes in arbitrary dimension

Research addendum, 13 December 2026. Proposed proof, not independently certified.

## 1. Statements

Fix $d\ge 2$, and write
$$
m=d-1,\qquad p=\frac{d-1}{d+1}.
$$
Use Euclidean volume and natural logarithms. For full-dimensional convex polytopes with vertices in $\mathbb Z^d$, let

* $N_d(V)$ count affine lattice equivalence classes of volume at most $V$;
* $H_d(V)$ count such classes of volume exactly $V$, for $d!V$ integral;
* $M_d(V)$ be the largest possible number of vertices at volume at most $V$;
* $V_d(n)$ be the minimum volume with exactly $n$ vertices.

**Theorem.** There are finite positive constants $C_d,B_d$, given by the local variational formula (7), with
$$
\boxed{\displaystyle
\lim_{V\to\infty} V^{-p}\log N_d(V)
=\lim_{\substack{V\to\infty\\d!V\in\mathbb N}}V^{-p}\log H_d(V)=C_d,\qquad
\lim_{V\to\infty}V^{-p} M_d(V)=B_d,\qquad
\lim_{n\to\infty} n^{-1/p} V_d(n)=B_d^{-1/p}.}
\tag{1}
$$

The cumulative count and minimum-volume limits are [Bárány, *Extremal problems for convex lattice polytopes: a survey*, §6, Open problem 4](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=8) and [§3, Open problem 2](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=5), respectively. The definition of $N_d$ there is cumulative, in §2. The exact-volume version has a separate last step here. We give variational values, not closed numerical evaluations. The planar minimum-volume limit is classical, and the planar count also admits a different primitive-vector formula. The point here is the unrestricted dimension.

This addendum uses geometric lemmas from [*Affine-area asymptotics for convex lattice polytopes*](PROOF.md), referred to below as **AA**. We specify them when used. Its fixed-lattice limit theorem alone does **not** justify taking an extremum over degenerating shapes.

### Mechanism

Represent classes in integer boxes with side lengths $a_1\le\cdots\le a_d$. After a subsequence, exactly $q$ of these are comparable to $a_d$; call them the fast directions. From a single sufficiently large source box construct arbitrarily large target boxes by multiplying the other side lengths by $\lambda$ and the fast ones by $\lambda^{1+1/q}$. This multiplies volume by $\lambda^{d+1}$.

After matching a large source patch to a small target patch of a quadratic graph, the slow projections of the lattices agree **exactly**. The fast sublattices have equal covolumes. Their shapes are averaged in dimension $q$, where the starting shape is nondegenerate. Arbitrary shears from the slow to the fast coordinates cost a vanishing linear perturbation because the ratio of every slow side to the largest side tends to zero. This last assertion is about a fixed source subdivision followed by a large source choice; no uniform equidistribution in a cusp is used.

## 2. Local data and the variational formula

A configuration is an unordered subset of the available points, without repetitions. For a finite family of configurations containing the empty set, let $T$ denote either the log of its size or the maximum cardinality of a member. Splitting a configuration among regions gives an upper bound by the sum of their local values, since a tuple determines its union. For arbitrary choices in disjoint regions that can be joined in convex position, one has the reverse lower bound. Passing to lattice equivalence classes in a polynomially bounded physical box loses $O(\log V)$ in log count: prescribing images of $d+1$ affinely independent vertices determines an affine map. We use this only for full-dimensional hulls.

Use coordinates $(u,z)\in\mathbb R^m\times\mathbb R$, with
$$
Q=(-1/2,1/2)^m,\qquad g(u)=|u|^2/2.
$$
Write $\mathcal C(t,D)$ for the finite configurations satisfying
$$
u_i\in D,\quad |z_i-g(u_i)|<t,\quad
|b_i-u_i|<t,\quad
z_k>z_i+b_i\cdot(u_k-u_i)\quad(k\ne i)
\tag{2}
$$
for some choices of $b_i$. We use the maps
$$
A_{\ell,y}(u,z)=(y+\ell u,\ g(y)+\ell y\cdot u+\ell^2z).
$$
They preserve the quadratic graph and scale height and slope errors by $\ell^2$ and $\ell$ respectively.

### Admissible data

Choose $1\le q\le d$, $k=d-q$, and split the ambient space as $\mathbb R^k\oplus F$, where $F$ is the last $q$ coordinate directions. Thus the fast coordinates in a template comprise the last $q-1$ horizontal coordinates and the vertical one. Choose a convex body $L$, positive numbers $a_1,\ldots,a_d$, and put $W=\prod_i a_i$. The reference lattice in the coordinates of $L$ is
$$
G=\operatorname{diag}(a_i^{-1})\,\mathbb Z^d.
$$
Choose $0<s<1$, $0<\eta<1$, $0<t<1/100$ and $\delta>0$. Choose finitely many affine isomorphisms $\Psi_j$ whose linear parts preserve $F$. Put
$$
D_*=\{(u,z):u\in sQ,\quad \eta< z-g(u)<3\eta\}.
$$
Impose the following geometric conditions.

1. The bands $\Psi_j(D_*)$ lie in the interior of $L$ and are pairwise disjoint. There is a compact convex body $K_0\subset\operatorname{int}L$ disjoint from the bands.
2. For every $(u,z)\in D_*$ and $|b-u|<\eta$, the image under $\Psi_j$ of the open half-space
$$
\{(w,v):v>z+b\cdot(w-u)\}
\tag{3}
$$
contains all other bands and $K_0$.
3. For use in the exact-volume step, require that all these open half-spaces in ambient coordinates also contain common open neighborhoods of a point $p_+$ maximizing the last coordinate of $L$ and a segment $[p_-,p_- -h e_d]$. Here $p_-$ is the lower endpoint of a vertical fiber through an interior point of $L$, $h>0$, and
$$
|\operatorname{conv}(K_0\cup\{p_- -h e_d\})|>|L|.
\tag{4}
$$
Require the neighborhoods to be disjoint from the bands. These extra conditions cost arbitrarily little in the upper-bound construction in §6; they are not needed to replicate at bounded volume.

Write $\mathcal L_j$ for the inverse image of $G$ under the **linear** part of $\Psi_j$. Let $D_j$ be its projection to the slow coordinates and $E_j=\mathcal L_j\cap F$. These are lattices of dimensions $k$ and $q$, respectively, by block triangularity. If $k=0$ omit the slow lattice everywhere. Set
$$
\beta_j=\operatorname{covol}(E_j),\qquad \Lambda_j=\beta_j^{-1/q} E_j.
$$

Choose finitely many disjoint nonempty Borel sets $U_i$ with compact closures and null boundaries for the invariant probability on the space $X_q$ of unimodular lattices in $\mathbb R^q$. Write $p_i$ for their probabilities. They need not cover $X_q$. For $q=1$ the space consists of a single lattice; take one cell of mass one.

For each $j,i$ use the following family of affine lattices in template coordinates. The underlying linear lattice must have

* slow projection $\delta^{-1} D_j$;
* intersection with $F$ of covolume $\delta^{-(q+1)}\beta_j$ and normalized shape in $U_i$.

All shears from slow to fast coordinates and all affine shifts are allowed. Define
$$
m_{ji}=\inf_{\text{these affine lattices}}\ 
  T\big(\mathcal C(2t,(1+t)Q)\text{ on the affine lattice}\big).
\tag{5}
$$
This is a finite minimum: a direct sum example exists, each class uses a bounded region, and possible values form a discrete set with no finite accumulation. Write
$$
\mathcal S_T=
\left(\frac{s}{(1+10\sqrt t)\delta}\right)^m
\frac{\sum_j\sum_i p_i m_{ji}}{(W |L|)^p}.
\tag{6}
$$
Our formula is
$$
\boxed{\displaystyle
C_d=\sup\mathcal S_{\log\mathrm{\ count}},\qquad
B_d=\sup\mathcal S_{\mathrm{max\ cardinality}},}
\tag{7}
$$
over the admissible data above. This uses finite-region template values and no unrestricted-volume asymptotic counts.

## 3. Equidistribution and lower replication

For $\ell>0$ and $y\in\mathbb R^m$ write $y_f$ for the last $q-1$ coordinates of $y$ and
$$
D^{(q)}_\ell=\operatorname{diag}(\ell^{1/q}I_{q-1},\ell^{-(q-1)/q}),
\qquad U_v=\begin{pmatrix}I_{q-1}&0\\-v^\top&1\end{pmatrix}.
$$
For $q\ge2$ we use the expanding-horosphere averaging in AA, (11) and the uniformity discussion after (13), **in dimension $q$**. For a bounded box $D\subset\mathbb R^m$, a relatively compact continuity set $U\subset X_q$, and $\Lambda$ in a fixed compact subset of $X_q$,
$$
\int_D {\bf1}\{D^{(q)}_\ell U_{y_f}\Lambda\in U\}\,dy
\ \longrightarrow\ |D|\,\mathbb P_{X_q}(U)
\quad(\ell\downarrow0)
\tag{8}
$$
uniformly on that compact set. This follows by integrating the slow variables trivially and applying [Kleinbock–Margulis, §1, Theorem 1.2](https://arxiv.org/pdf/math/0702433#page=2) with block sizes $1,q-1$ after moving the vertical coordinate first. Continuous test functions give the continuity-set assertion by approximation. Boxes differing by volume $o(1)$ and the parameter $s y_f$ in place of $y_f$ at fixed $s>0$ also work by comparison or change of variables. For $q=1$ the formula holds identically.

Fix admissible data, and for $\lambda\to\infty$ use the target lattice
$$
G_\lambda=
\operatorname{diag}(\lambda^{-1} I_k,\lambda^{-1-1/q} I_q)\,G.
$$
Its covolume is $(W\lambda^{d+1})^{-1}$. In chart $j$ use subblocks centered at $y$, with the full map from template coordinates to ambient coordinates
$$
\Psi_j\circ S\circ A_{\ell,y},\qquad
S(u,z)=(s u,s^2z+2\eta),\qquad
\ell=\frac{\delta}{s\lambda}.
\tag{9}
$$
The pulled-back affine lattice has slow projection $\delta^{-1}D_j$ for its linear part. Its fast intersection has covolume $\delta^{-(q+1)}\beta_j$ and shape
$$
D^{(q)}_{s\ell} U_{s y_f}\Lambda_j .
\tag{10}
$$
Indeed, the slow quotient of $\Psi_j^{-1}$ and its restriction to $F$ commute with the corresponding scalar rescalings. On $F$ the linear part of $S A_{\ell,y}$ is a shear of slope $s y_f$ after the diagonal map with factors $s\ell$ horizontally and $(s\ell)^2$ vertically. The inverse has determinant $(s\ell)^{-(q+1)}$, canceled by the fast covolume rescaling $\lambda^{-(q+1)}$ up to the factor $\delta^{-(q+1)}$. This also proves (10).

Use a translated grid of centers with spacing $(1+10\sqrt t)\ell$ in $(1-(1+t)\ell)Q$. At centers with (10) in $U_i$, take the local family in (5) for the actual affine lattice, and use only the empty set elsewhere. Before applying $S$, the points have horizontal coordinates in $Q$, height errors at most $2t\ell^2$, and slope errors at most $2t\ell$. For distinct used blocks the horizontal distances $R$ are at least $(10\sqrt t-t)\ell$, so the strict support gap is at least
$$
R^2/2-4t\ell^2-2t\ell R>0 .
$$
After $S$ these configurations fall in $D_*$ with slope errors less than $\eta$ for all large $\lambda$. Arbitrary choices within and between charts therefore keep all selected points strictly exposed by (2), (3). The block regions are disjoint.

Averaging the sum of the lower bounds $m_{ji}$ over translations of the grid gives the integral over the allowed centers divided by the grid cell volume. By (8) and (10), some choices of grids give a total of at least
$$
\lambda^m\left(\frac{s}{(1+10\sqrt t)\delta}\right)^m
 \left(\sum_{ji} p_i m_{ji}-o(1)\right).
\tag{11}
$$
Only fixed cells are tested. In particular this argument does not require measurability of an optimizer as a function of lattice shape. After choosing the translated grids there are finitely many blocks.

Add fixed lattice anchors in $K_0$ spanning the space, possible since $G_\lambda$ has covering radius tending to zero. All selected points are still strictly exposed and recoverable from the hull, since the anchors are outside all bands. Return to the integer lattice by the inverse diagonal rescaling. All physical coordinates are polynomially bounded in $\lambda$, and the volume is at most $\lambda^{d+1}W|L|$. Choosing $\lambda=(V/(W|L|))^{1/(d+1)}$ proves that the two cumulative lower limits in (1) are at least (7). The loss for equivalence is only $O(\log\lambda)$. By the classical [Bárány–Vershik and Andrews bounds](https://www.renyi.hu/~barany/cikkek/52.pdf#page=1), the suprema are finite.

## 4. Extracting a source family

Consider a limsup sequence for either cumulative statistic, writing $b$ for its value after division by $V^p$. It is positive by the classical order bounds (or by the fixed-lattice examples in AA). In the counting case we can discard classes of volume below $cV$ for a sufficiently small fixed $c>0$ by the cumulative upper bound. In the vertex case the extremizers already have volume at least $c V$ by Andrews' bound.

Apply the lattice box lemma [Bárány's survey, Lemma 6.2](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=7). Retain representatives in a common box with positive integer side lengths $a_1\le\cdots\le a_d$ and $cV\le W\le C V$. There are polynomially many choices, so this selection costs $o(V^p)$ in log count. Divide the coordinates by $a_i$, obtaining the lattice $G$ of §2 in the unit cube. Pass to a subsequence so that $V/W\to v>0$, all $a_i/a_d$ converge, and let $q$ count the positive limits. As before these are the last $q$ coordinates.

In fact $a_1\to\infty$. To see this, slice the unscaled box by the $a_1+1$ integer hyperplanes perpendicular to its shortest coordinate. Points in convex position in each slice contribute at most $C_d(W/a_1)^{(d-2)/d}$ to either statistic when $d\ge3$, by the box bound AA (4) in dimension $d-1$. Its spanning hypothesis holds since all sides are positive integers. Thus a bounded shortest side gives $o(V^p)$, impossible. For $d=2$ each slice contributes at most two vertices or $O(\log(2+W))$ in log count, with the same conclusion.

Select further so that all retained hulls approach one fixed convex body $L$ in Hausdorff distance, preserving $(b-o(1))V^p$ in the statistic. Indeed cover the space of compact convex subsets of the unit cube by finitely many balls of radius $1/j$ and use a diagonal subsequence with the log of the covering number $o(V^p)$, retaining a most populated ball. A subsequence of its centers converges. By continuity of volume and our lower cut on the volume, $0<|L|\le v$.

For later use the crude box bound AA (4) is as follows. In a bounded parallelepiped of volume $U$, for available affine lattice of covolume $W^{-1}$ and whose points in the box affinely span the space, the two statistics for all configurations in convex position are at most
$$
C_d (W U)^p .
\tag{12}
$$
This follows by changing lattice coordinates and applying the full-dimensional count and vertex bounds; lower-dimensional sets can be completed using points in the box. In our source coordinates $a_1\to\infty$ suffices for spanning in every fixed full-dimensional box. Thus the small-projection proof AA (5) applies with normalization $W^p$: in a thin enough fixed neighborhood of the graph of a convex Lipschitz function over a compact subset of base measure $<\epsilon$, the upper contribution divided by $W^p$ is at most $C\epsilon^{1-p}$ for all sufficiently large sources. The proof uses only finitely many **fixed** parallelepipeds before taking the limit.

## 5. Adapted quadratic charts and compact recurrence

We describe precisely the adaptation of AA §§4–6 to the split of coordinates. It takes place at the **fixed** limiting body $L$. We require the following selection property. Given $\epsilon>0$, we may first fix a compact subset $\mathcal K\subset X_q$. For arbitrarily prescribed accuracy $\tau>0$, and fixed $s<1$ and sufficiently small $\eta>0$ depending on $1-s$, we can then choose finitely many charts $\Psi_j$ as in §2 with the following properties:

* They meet geometric conditions 1–3 of §2, independent of the source size.
* The fast shapes $\Lambda_j$ above are in $\mathcal K$ for all sufficiently large sources. Writing $J_j=|\det D\Psi_j|$, we have $\sum_j J_j^p\le \Omega(L)+1$, where $\Omega$ is affine surface area.
* All retained source configurations can be split into subtuples in the charts, each satisfying $\mathcal C(\tau,Q)$ after pullback, and a remainder whose two local statistics are at most
$$
W^p\,o_\epsilon(1).
\tag{13}
$$
Here $o_\epsilon(1)\to0$ as $\epsilon\downarrow0$, independently of the subsequent accuracy. The threshold on the source size can depend on all choices. The piece in each chart lies in the source lattice pulled back by $\Psi_j$.

Here are the details.

**Adapted bases.** On the boundary of $L$, at almost every point there is a graph chart with second-order expansion
$$
f(x_0+w)=f(x_0)+b_0\cdot w+\tfrac12 w^\top H w+o(|w|^2),\qquad H\ge0
$$
by Alexandrov's theorem. In the positive definite part we can omit points where the normal annihilates $F$: these form a null set. Indeed in a fixed orthonormal lower graph chart this condition puts the gradient in a null affine subspace or is impossible. Null sets of gradients pull back to null sets of positive definite base points by the inverse-Lipschitz decomposition in AA §4: locally at each such $x$, the quadratic lower gap implies $|\nabla f(y)-\nabla f(x)|\ge c_x|y-x|$ at nearby differentiability points, and one partitions by common positive bounds, radii and small diameters.

Consequently up to arbitrarily small losses in graph area and affine measure, positive definite pieces can be taken as finitely many lower charts with vertical coordinate a signed **fast** coordinate axis. This is possible at each differentiability point with nonzero fast normal component since the base projection is interior and the vertical fiber enters the body there. One can first use a countable cover and then restrict to compact pieces; second-order expansions hold almost everywhere in the new charts, with positive definiteness equivalently given by positive curvature. Keep slow coordinates first, permuting and reflecting only fast coordinates. Remove small neighborhoods of two fixed points $p_+,p_-$ as in §2 at arbitrarily small cost in both measures. The singular part can be treated in the unrestricted finite chart cover of AA §4.

At a positive center choose a basis matrix $C$ in the horizontal space such that $C^\top H C=I$ and $C$ preserves the last $q-1$ horizontal coordinates as a subspace. Apply Gram–Schmidt for $H$ to these directions first, then to the remaining directions, and order the columns with slow ones first. Thus $C$ is block lower triangular, with fast block $C_f$. The affine map for this chart in the indicated coordinates is
$$
\Psi(u,z)=
(x_0+r C u,\ f(x_0)+r b_0^\top C u+r^2 z).
\tag{14}
$$
Its linear part preserves $F$. It has $J=r^{d+1}|\det C|$ and satisfies
$$
J^p=|x_0+r C Q|_m\,(\det H)^{1/(d+1)}.
\tag{15}
$$
The transformed graph converges uniformly to $g$ on $2\overline Q$ with all its subgradients on $\overline Q$ uniformly close to $u$, by the finite-difference argument in AA §4. Restrict on compact cores to uniform bounds on $H,H^{-1}$, so $C,C^{-1}$ are uniformly bounded. All discarded areas and affine measures can be made arbitrarily small.

**Fast recurrence.** The fast part of $G$ normalized to covolume one converges in each signed coordinate chart to a fixed unimodular lattice $\Lambda^0$, because the $q$ fast sides have positive limiting ratios to $a_d$. For fixed $r$ the normalized shape after pulling back the fast sublattice by (14) converges to
$$
|\det C_f|^{1/q}\operatorname{diag}(C_f^{-1},1)
D^{(q)}_r U_{(b_0)_f}\Lambda^0.
\tag{16}
$$
Indeed on $F$ one first subtracts the fast slope from the vertical coordinate, then applies the horizontal inverse basis and the inverse scalings. For $q=1$ all shapes are the same.

For $q\ge2$ exhaust $X_q$ by compact continuity sets of probabilities tending to one. For almost every fast slope the last two factors acting on $\Lambda^0$ in (16) visit some one of these compact sets infinitely often for $r=1/n\downarrow0$. This follows from (8) on each bounded slope box: for each compact set the proportion eventually avoiding it is at most the probability of its complement, by Fatou's lemma. Intersect the eventual-avoidance sets over the exhaustion. Exceptional fast slopes give a null set of full slopes by Fubini, hence a null set of positive centers by the inverse-Lipschitz assertion above. Discarding an arbitrarily small additional portion of the boundary, one can take a common compact set in all retained charts. The first factors in (16) range over a compact family up to taking closure. Enlarge the resulting compact range to a compact neighborhood $\mathcal K$.

This choice precedes $\tau$. The recurrent radii are arbitrarily small at each retained center. Once finitely many patches and their radii have been selected, the actual source shapes lie in $\mathcal K$ for every sufficiently large source by convergence for those **fixed** radii. Uniform recurrence for a varying initial lattice is not needed.

**Selection and protection.** Take disjoint compact cores as in the finite selection of AA §4, in disjoint ambient chart neighborhoods, with the losses above as small as desired. The unit outward normal at each positive center has strictly positive supporting gap against each of $p_+,p_-$. Indeed the positive quadratic gap makes its supporting face a singleton by convexity. These gaps have a common positive lower bound by compactness, since the normal varies continuously on the set of regular points. All planes arising from (3) after (14) have normals converging uniformly to the center normal as $r\to0$: their graph slopes are $b_0+r C^{-\top} b$, with $b$ bounded. Their base points converge uniformly to the centers. Hence there are fixed small open neighborhoods of $p_+,p_-$ that are contained in all the required strict half-spaces for sufficiently small radii. Make the neighborhoods disjoint from the cores and choose $h>0$ small enough for the segment of §2. The point $p_- -h e_d$ is outside $L$. Its convex hull with $L$ strictly increases volume, so a sufficiently slight homothetic contraction $K_0$ of $L$ toward an interior point satisfies (4). Since $K_0\subset\operatorname{int}L$, all the same half-spaces contain it, and all bands avoid it, if the radii are sufficiently small.

Require that the graph $F_j$ after (14) satisfy $\sup_{\overline Q}|F_j-g|<\eta$, and that its height and subgradient errors are also less than $\tau/3$. Choose
$$
(1-s)^2/8>(4+\sqrt m)\eta .
$$
Each band lies inside $L$ since there is vertical room in the chart. For $(u,z)\in D_*$ and $|b-u|<\eta$ one has on $w\in\partial Q$
$$
F_j(w)-z-b\cdot(w-u)
\ \ge\ (1-s)^2/8-(4+\sqrt m)\eta>0.
$$
Thus the part of $L$ on or below that plane lies in the base column of $Q$, by joining any offending point by a segment to $(u,z)$, and its transformed vertical coordinate stays bounded. These caps shrink into the prescribed chart neighborhoods. Within a chart group the base columns are disjoint; across groups the ambient neighborhoods are disjoint. This proves all required protection, as in AA (19).

Use the finite Vitali selection AA (17) with the recurrent radii. Its proof needs only the availability of arbitrarily small radii, bounded eccentricity of the base sets and the identity (15) at Lebesgue points of the affine density. It gives the stated bound on $\sum_j J_j^p$. Singular patches are chosen as in AA §4 with $H$ replaced by $H+\gamma I$ for small $\gamma>0$ and unrestricted bases, with the sum of their corresponding powers $J^p$ less than $\epsilon$. They need not be used in the lower packing. The remaining compact boundary set has graph area less than $\epsilon$, with the losses taken small enough throughout.

Finally use the Hausdorff-to-support transfer in AA §5. In a thin fixed tube over a positive patch, restricted to base $Q$, all sufficiently close hulls have heights and all outward lower slopes within $\tau$ of the model in (2). Otherwise a limit of violating points and unit normals would contradict the strict error margins on $\overline Q$ for $L$. Every vertex has a strictly exposing plane. Singular patches cost $O(\epsilon W^p)$ by (12), and the residual costs $O_L(\epsilon^{1-p} W^p)$ by the small-projection estimate, using the original fixed finite cover of the boundary for that residual. These neighborhoods cover the vertices for all sufficiently close hulls. This establishes (13) and the selection property.

## 6. Matching the two lattice scales

We now prove that $b$ from §4 is at most the corresponding supremum in (7). Fix small $\epsilon>0$ and choose the compact range $\mathcal K$ of §5. Fix $s$ close to one, $\eta$ as required there, and $t$ small. Choose disjoint relatively compact continuity cells $U_i$ of total probability greater than $1-\epsilon$ so small that two shapes in one cell are related by a linear map $B_f$ of determinant one as close to the identity as desired in terms of $t$. This follows by covering a compact core by small continuity balls using local sections of the lattice quotient, then subtracting earlier balls. In dimension one take $B_f=1$.

Choose $0<\delta<\epsilon$ sufficiently small that (8), for $\ell=\delta$, gives for all $\Lambda\in\mathcal K$
$$
\sum_i\left|\int_{(1+\delta)Q}
 {\bf1}\{D^{(q)}_\delta U_{y_f}\Lambda\in U_i\}\,dy-p_i\right|<\epsilon ,
\tag{17}
$$
including the small change in box volume. Only now select the fixed patches of §5 with $\tau=t\delta^2/2$. Choose a sufficiently large source from the subsequence; all $a_i$, $D_j$, $\beta_j$, $\Lambda_j$, and the data in (5) now refer to this source.

For the upper subdivision in chart $j$, use translated grids of side $\delta$ in the $u$-base. The centers of cubes meeting $Q$ lie in $(1+\delta)Q$ up to null boundaries. Pulling back a subtuple in such a cube by $A_{\delta,y}$ gives (2) with parameters $(t,Q)$ since the errors scale by $\delta^{-1}$ and $\delta^{-2}$. Grid boundaries are avoided for almost every translation. As in (10), the affine lattice has the required slow projection and fast covolume of (5), and its fast shape is $D^{(q)}_\delta U_{y_f}\Lambda_j$.

**Shear matching.** For all sufficiently large sources, whenever this shape belongs to $U_i$, the local value for $(t,Q)$ is at most $m_{ji}$. We prove this uniformly over the centers and over every comparison lattice in (5).

The underlying slow projected lattices agree and the fast covolumes agree. Map the source fast sublattice onto the comparison fast sublattice by $B_f$ as above. Write $D$ for a basis matrix of their common slow projection. The block form of the fixed chart (14) gives
$$
\|D\|=O(1/a_1),\qquad \|D^{-1}\|=O(a_k)
\quad(k>0).
$$
All constants here may depend on the fixed charts, $\delta$ and cells. The fast covering radius of the comparison lattice in $F$ is $O(1/a_d)$ since the fast sides have positive limiting ratios to $a_d$, the charts and $\delta$ are fixed, and the normalized shapes have compact closure.

For each column of $D$ choose a source lift. Choose a comparison lift of the same column so that its fast part is within $O(1/a_d)$ of $B_f$ applied to the source fast part, by changing it by a comparison fast lattice vector. Put these fast differences into a matrix $E$. Then
$$
B=\begin{pmatrix} I_k&0\\ ED^{-1}&B_f\end{pmatrix}
$$
maps the entire linear source lattice onto the comparison one, since the lifts together with the fast sublattice generate. Its off-diagonal block is $O(a_k/a_d)=o(1)$. For $k=0$ simply use $B_f$. Any remaining affine shift can be aligned by a translation of size $O(1/a_1)+O(1/a_d)=o(1)$: first approximate the slow component by $D\mathbb Z^k$, then use the fast covering radius. There is no bound required on the original lifts or shears.

If the shape cells were sufficiently small and the source sufficiently large, this affine change carries the entire family for $(t,Q)$ injectively into the comparison family for $(2t,(1+t)Q)$. Indeed heights and base coordinates vary uniformly little on a bounded box, and the normals $(b_i,-1)$ transform by $B^{-\top}$ with uniformly small error after normalizing the last coordinate. Strict support is preserved exactly. This proves the claim upon taking the infimum in (5).

**Size bounds for the averaging.** Both the source local values, including those outside the cells, and the numbers $m_{ji}$ are at most
$$
C_d (W J_j \delta^{d+1})^p .
\tag{18}
$$
In template coordinates all candidate points are in a fixed dimensional box, the covolume is $(WJ_j\delta^{d+1})^{-1}$, and the spanning hypothesis of (12) holds for a fixed slightly larger box at large sources. For the source this follows directly by applying the fixed chart and the bounded family of inverse block maps at fixed $\delta$ to the fine mesh $G$. For the comparison lattices use the same two-stage covering argument as for the shifts. In particular (18) has a dimensional constant independent of the number and sizes of charts or cells; only the threshold for the source may depend on these choices.

Average over grid translations as in §3. The integrals for the cells are given by (17), and the residual centers outside the cells have total measure $O_d(\epsilon)$. With (18), $\delta^{(d+1)p}=\delta^m$ and the selection bound $\sum_j J_j^p\le\Omega(L)+1$, this gives
$$
(b-o(1))V^p
\le \delta^{-m}\sum_{ji}p_i m_{ji}
     + W^p\big(o_\epsilon(1)+O_{d,L}(\epsilon)\big).
\tag{19}
$$
Here the first $o(1)$ tends to zero along the source sequence. For each translation one can use the deterministic upper bound furnished by its center shapes for **all** the finitely many configurations; averaging thus needs no selection of an optimal source subtuple.

By (6) the leading term on the right is
$$
\left(\frac{1+10\sqrt t}{s}\right)^m (W |L|)^p\,\mathcal S_T.
$$
Since $W/V$ stays bounded and $\lim W |L|/V=|L|/v\le1$, taking the large-source limit in (19) bounds $b$ by the supremum in (7) times the displayed prefactor, up to errors tending to zero with $\epsilon$. Let $s\uparrow1$, $t\downarrow0$ and $\epsilon\downarrow0$. This proves both cumulative limits.

## 7. Minimum volume

A polytope with at least $n\ge d+1$ vertices contains the convex hull of $n$ of them, including an affine basis, which has exactly those $n$ vertices. It follows that $V_d(n)\le V$ if and only if $M_d(V)\ge n$. Minima exist by discreteness of normalized volumes and the examples on the integer moment curve. Inverting the positive asymptotic $M_d(V)\sim B_d V^p$ gives the last limit in (1).

## 8. Exact volume

The cumulative theorem is already proved. To obtain the same count constant at **every** prescribed volume we make two local changes, using the extra protection in condition 3 of §2. We use [Bárány and Yuan, *Volumes of convex lattice polytopes and a question of V. I. Arnold*, Theorem 1.1](https://arxiv.org/pdf/1403.0437#page=1): for integer $r$ the simplex
$$
S_r=\operatorname{conv}(0,r e_1,\ldots,r e_d)
$$
contains lattice polytopes containing its full opposite facet $\operatorname{conv}(r e_1,\ldots,r e_d)$ with every integer normalized volume between $c_d r^{d-1}$ and $r^d$. We only need to remove $o(r^d)$ normalized volume. Normalized volume in this section means $d!$ times ordinary volume in the **physical integer lattice**.

Fix admissible data. Choose $\theta>0$ arbitrarily small with $|L|+3\theta$ less than the volume on the left of (4). In (9) now use
$$
\lambda=\left(\frac{V}{W(|L|+\theta)}\right)^{1/(d+1)},
$$
with $d!V$ integral. The target in the coordinates of $L$ is volume $|L|+\theta$. Add finitely many fixed lattice anchors in $K_0$, approximating a finite set of interior points of $K_0$ well enough that the hull of the anchors and $p_- -h e_d$ has volume greater than $|L|+2\theta$, also after a sufficiently small perturbation of this last point. This is possible by (4), continuity of volume and mesh convergence. Include an affine basis.

Write $A_i=a_i\lambda$ for $i\le k$ and $A_i=a_i\lambda^{1+1/q}$ otherwise. The transformation back to physical coordinates is multiplication by $\operatorname{diag}(A_i)$. Thus $A_d\asymp\lambda^{1+1/q}$, $\min A_i\gg\lambda$, and $\max A_i=O(A_d)$, with constants allowed to depend on the fixed data.

**Two extra vertices.** Take a fixed apex close to $p_++\gamma e_d$ with $\gamma>0$ small, rounded in the physical integer coordinates. The second point runs from near $p_-$ to near $p_--h e_d$, holding its first $d-1$ rounded coordinates fixed and changing its last physical integer coordinate one unit at a time. Both points in the coordinates of $L$ remain in the protected open neighborhoods of §2 for sufficiently small $\gamma$ and large $\lambda$. At the start, the convex hull of all chosen points has volume below $|L|+\theta$ in those coordinates: the anchors and band points belong to $L$, and the two points lie arbitrarily close to $L$ by taking $\gamma$ small and the mesh fine. At the end it has volume above the target by the anchor condition.

At consecutive steps the Hausdorff change in the coordinates of $L$ is at most $1/A_d$. Volume is Lipschitz for convex sets in a fixed bounded region under this perturbation, for instance by the outer parallel volume formula and boundedness of intrinsic volumes. Consequently at the first step attaining or passing the target the physical normalized overshoot is a nonnegative integer bounded by
$$
O(\lambda^{d+1}/A_d)=O(\lambda^{d-1/q})=o(\lambda^d).
\tag{20}
$$
No monotonicity of the volume path is needed.

**A protected unimodular corner.** In fact we include the following auxiliary base vertices throughout the preceding path. Center physical integer coordinates $x$ at the fixed apex. Every band point, anchor and moving point then has $-x_d\ge c A_d$ for some fixed $c>0$ and $|x_i|\le C A_d$: the apex is strictly above the top supporting hyperplane. Choose a sufficiently large fixed integer $N$, and use the unimodular coordinates
$$
w_d=-x_d,\qquad w_i=x_i-Nx_d\quad(1\le i<d).
$$
All these points have nonnegative $w$ coordinates and $\sum w_i\ge cA_d$. Let $r=\lfloor c_1\lambda\rfloor$ with $c_1>0$ fixed sufficiently small and include the $d$ points $w=r e_i$. The whole simplex $S_r$ in these coordinates lies within $O_N(c_1)$ of the apex in the coordinates of $L$, because $\min A_i\gg\lambda$. Choose $c_1$ after $\gamma,N$ so the whole simplex is in the protected neighborhood of $p_+$ and the starting volume is still strictly below the target. Thus these extra points do not change the path argument or (20). Also $cA_d>r$ for large $\lambda$.

The full hull just before the correction is a union of $S_r$ with the hull of all non-apex points, including the base points. The latter hull is in the nonnegative orthant with $\sum w_i\ge r$ and contains the full common facet. Any segment across the two pieces meets that facet, so the union is convex and volumes add. The same holds after replacing $S_r$ by any convex subset containing that facet. Since (20) is $o(r^d)$, the Bárány–Yuan theorem supplies exactly the required replacement lattice polytope. The resulting physical volume is precisely $V$.

All band points remain strictly exposed and no additional point can enter a band. The chosen configuration is recovered from the vertices of the final hull lying in the bands, even though the moving point and the corner correction may depend on it. Physical positions remain polynomially bounded in $\lambda$, so the same loss for equivalence as in §3 applies. From (11) the normalized log count at exact volume is at least
$$
\left(\frac{|L|}{|L|+\theta}\right)^p\mathcal S_{\log\mathrm{\ count}}-o(1).
$$
Let $\theta$ tend to zero and take the supremum. The upper bound follows from $H_d(V)\le N_d(V)$, completing (1).

## Scope

The two constants are obtained by the same transfer mechanism but need not be expressible in terms of each other. The argument does not assert an extremizing shape, a unique degeneracy regime, or a finer-than-logarithmic estimate for the counts. It uses no equidistribution for an unbounded family of initial lattice shapes.


The exact-volume leading-order bounds used for context are due to I. Bárány, [*A note on the number of lattice polytopes*](https://www.renyi.hu/~barany/cikkek/130.pdf), and the alternative argument of Bárány–Yuan cited above. They give the order of magnitude; the present assertion gives the limiting constant.

The [point-statistics companion](POINT-STATISTICS.md) gives exact lattice-point-count asymptotics, the fixed-dimensional quantitative Helly asymptotic, and the Cai–Zhang–Liu limits for real affine classes.
