# The logarithmic constant for inequivalent convex lattice polygons

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Statement

Two full-dimensional convex lattice polygons are equivalent if an affine automorphism of $\mathbb Z^2$ carries one to the other. Let $H(A)$ count their equivalence classes of area exactly $A$, and $N(A)$ count the classes of area at most $A$. Use natural logarithms.

**Theorem.** There is an absolute constant $0<\mathfrak c<\infty$ given by (3) below such that
$$
\boxed{\displaystyle
\lim_{\substack{A\to\infty\\2A\in\mathbb N}} A^{-1/3}\log H(A)
=\lim_{A\to\infty} A^{-1/3}\log N(A)=\mathfrak c.}
\tag{1}
$$

The second limit is [Bárány, *Extremal problems for convex lattice polytopes: a survey* (2008), §10, Open problem 6](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=14), with the cumulative convention in §2. The exact-area convention is that of [Bárány and Pach (1992)](https://www.renyi.hu/~barany/cikkek/48.pdf#page=2) and [Bárány and Yuan (2014), §2](https://arxiv.org/pdf/1403.0437#page=2). The order $\log H(A)\asymp A^{1/3}$ is classical; the issue is the existence and value of the leading constant. The answer here is an explicit variational formula, not a closed-form evaluation. It involves no asymptotic polygon counts.

There are two competing regimes. An area-normalizing linear map can leave the short dimension of a representative comparable to $A^{1/3}$; then one coordinate of the primitive edge vectors is still discrete in the limiting counting measure. The proof retains this second regime. A local adjustment in a free angular sector achieves the exact area without paying an exponential cost.

## 2. Formula for the constant

For $z\in\mathbb R^2\setminus\{0\}$ let $\arg z\in[0,2\pi)$ be its polar angle. For a finite positive measure $M$ with finite first moment, put
$$
v(M)=\int z\,dM(z),\qquad L(M)=\int |z|\,dM(z),\qquad
\mathcal A(M)=\frac12\iint_{\arg z<\arg w}\det(z,w)\,dM(z)dM(w).
\tag{2}
$$
Call $M$ closed if $v(M)=0$. For closed $M$ the cut for the angular order is immaterial: cycling two blocks interchanges their cross contribution, which vanishes since their vector totals are negatives. For a finite list of vectors with sum zero, sorting them by angle gives the oriented edge sequence of a convex polygon after combining parallel edges of the same direction, unless all are collinear. Indeed, relative to each directed edge, the subsequent increments in the left normal direction are first nonnegative and then nonpositive and sum to zero. The curve stays on the correct side of each edge line. Its area is (2) by the shoelace formula; an atom of mass $a$ at $z$ here represents the edge $az$.

Use either one of the following reference measures:
$$
\omega_{\rm plane}=\zeta(2)^{-1}\,dx\,dy,\qquad
\omega_{\rm rows}=\sum_{s\in\mathbb Z\setminus\{0\}}
       \frac{\varphi(|s|)}{|s|}\,dx\,\delta_s(dy),
$$
where $\varphi$ is Euler's totient with $\varphi(1)=1$. Set
$$
\mathcal E(r)=(1+r)\log(1+r)-r\log r\quad(r>0),\qquad \mathcal E(0)=0.
$$
This is increasing and concave. For each choice of $\omega$, take nonnegative step functions $\rho$ constant on finitely many disjoint bounded polygonal cells and zero outside them. Require the closures of the cells to miss the coordinate axes and their boundaries to be $\omega$-null. Open or half-open conventions on null boundaries are immaterial. Allow in addition any finite list of nonzero vectors $a_1,\ldots,a_k$. Our constant is
$$
\boxed{\displaystyle
\mathfrak c=
\sup_{\omega,\rho,a_1,\ldots,a_k}
\left\{\int\mathcal E(\rho)\,d\omega:
\ M=\rho\omega+\sum_{j=1}^k\delta_{a_j},\
 v(M)=0,\quad 0<\mathcal A(M)\le1\right\}.}
\tag{3}
$$
The extra vectors permit deterministic edges at no entropy charge. The supremum is positive: take small opposite squares off the axes in the plane regime with equal positive density. Their angularly ordered vector distribution is closed and encloses positive area (or add two small independent pairs of opposite atoms to a sufficiently small positive density). Scale all edge lengths down as needed. Scaling by $c>0$ means replacing $\rho$ by $c\rho$ and each $a_j$ by $c a_j$. It multiplies area by $c^2$ and preserves at least $\min(1,c)$ times the entropy. Finiteness will follow from the lower construction and the classical upper bound.

Here is an elementary continuity observation we will use repeatedly. Partition the angular order into sectors of width at most $\eta$. Between distinct sectors the integral in (2) depends only on their vector totals. Within sectors the sum of absolute contributions is at most $\eta L(M)^2/2$. Consequently for two measures of bounded length, the area error is $O(\eta)$ plus a constant times the sum of the norms of the sector-total differences. Also adding edges of total length $\delta$ changes (2) by at most $L(M)\delta+\delta^2/2$. Moving finitely many nonzero atoms by amounts tending to zero preserves the area in the limit for closed measures: choose an angular cut away from those atoms and use that at an angular crossing the determinant vanishes. Equivalently use the sector estimate with sector boundaries missing the atoms and this cut.

## 3. Primitive slots and the entropy of discarded vectors

Write $T=A^{1/3}$. A polygon, up to translation, is determined by the nonnegative integer multiplicities $k_{r,s}$ of its oriented primitive edge vectors $(r,s)\in\mathbb Z^2$; a multiplicity $k$ represents the one edge $k(r,s)$. Normalize physical coordinates by division by $S_x,S_y$ respectively, where
$$
S_x S_y=T^3,\qquad X=S_x/T,\quad Y=S_y/T,\qquad XY=T.
$$
Associate to a primitive vector its slot $z=(r/X,s/Y)$. In normalized coordinates the edge is $(k_{r,s}/T)z$. Thus the measure $\sum(k_{r,s}/T)\delta_z$ of a polygon of area $A$ is closed and has area one.

We need two cases of the primitive-vector count. For a fixed polygonal cell $U$ as in (3),
$$
\frac1T\#\{\text{primitive slots in }U\}\ \longrightarrow\ \omega(U)
\tag{4}
$$
in the following regimes:
* $X=T,\ Y=1$: use $\omega_{\rm rows}$. Each fixed row $s\ne0$ gives primitive horizontal coordinates in exactly $\varphi(|s|)$ residue classes modulo $|s|$.
* $X,Y\to\infty$: use $\omega_{\rm plane}$. For a rectangle in one open quadrant, apply Möbius inversion for the common divisor up to $O_U(\min(X,Y))$. For each divisor $j$ the nonprimitive grid count is $T|U|/j^2+O_U((X+Y)/j+1)$. The summed error divided by $T$ tends to zero since $\log(2+\min(X,Y))/\min(X,Y)\to0$. Approximate polygonal cells from inside and outside by rectangles. This proves (4). In the row case horizontal cuts can always avoid integer heights.

For $n_T$ slots in a cell, the number of ways to give them total multiplicity $K_T$ is $\binom{K_T+n_T-1}{n_T-1}$ for $n_T\ge1$. If $n_T/T\to w>0$ and $K_T/T\to m$, its logarithm divided by $T$ tends by Stirling's formula to
$$
w\mathcal E(m/w).
\tag{5}
$$
If $n_T=o(T)$ and $K_T=O(T)$, the normalized logarithm tends to zero by the same estimate, using the continuous value at $w=0$ (empty cells can support only zero multiplicity).

We record a tail bound for counting multiplicities with
$$
\sum k_{r,s}|z|_1\le C T,\qquad |z|_1=|r|/X+|s|/Y.
\tag{6}
$$
For any subset of slots, the log count on those slots divided by $T$ is at most
$$
C\theta+\frac1T\sum_z F_\theta(|z|_1),\qquad
F_\theta(a)=-\log(1-e^{-\theta a}),\quad\theta>0.
\tag{7}
$$
This follows by multiplying geometric series. The four primitive axis slots contribute $o(1)$ in all uses below since $X,Y$ and their reciprocals are polynomially bounded in $T$.

If $X,Y\ge1$, the normalized log count on slots outside
$$
\epsilon_0<|z_i|<M_0\quad (i=1,2)
$$
can be made arbitrarily small. Indeed choose $\theta$ small first. For off-axis slots drop primitivity and compare the decreasing integrand in each quadrant to its integral over the grid rectangles extending toward the axes. Their areas are $1/T$. The strips near either axis are controlled by the corresponding integrals with that coordinate at most $\epsilon_0$ in absolute value, and the large coordinates by the integrals where at least one absolute coordinate is at least $M_0-1$. The function $F_\theta(|z|_1)$ is integrable on the plane. Take $\epsilon_0$ small and $M_0$ large, avoiding integer cuts for the rows. Including or excluding equality on these cut lines does not affect the argument.

If $Y\to0$, **all** slots together give normalized log count tending to zero under (6). In fact the off-axis sum in (7), with the factor $1/T$, is bounded by
$$
\frac4T\sum_{j\ge1}\frac{1}{j(e^{\theta j/X}-1)(e^{\theta j/Y}-1)}
\le \frac4{\theta Y}\sum_{j\ge1}\frac{1}{j^2(e^{\theta j/Y}-1)}=o(1).
$$
Now let $\theta\downarrow0$.

## 4. Exact-area lower bound

Fix any admissible data in (3) of positive entropy and write $E$ for its entropy. We construct polygons of every sufficiently large half-integral area $A$ with normalized log count at least $E$ up to an arbitrarily small error. First arrange a spare angular sector about the positive horizontal direction.

The step-function support is a positive angular distance from that direction. Split any atom on the positive horizontal ray into two vectors, each with half its first coordinate and opposite tiny nonzero second coordinates, preserving their sum. Add a pair of small opposite vertical vectors, one marked as a **reserve vector**. These changes can be made so small that the area remains positive and at most $1+\epsilon$ for any prescribed small $\epsilon>0$. By finiteness of the atom list, all directions now miss
$$
\{(x,y):x>0,\ |y|<\gamma x\}
$$
for some $\gamma>0$. Add the pair $(b,0),(-b,0)$ where $b>0$ is small enough that the new area $A_0$ remains positive and at most $1+2\epsilon$. Choose a small $\kappa>0$ with $\kappa<\gamma/1000$ and $\kappa b^2<\epsilon$, and scale all edge lengths as above by
$$
c=\sqrt{(1-\kappa b^2)/A_0}.
$$
The new closed measure has area $1-\kappa b^2$, baseline length $cb$, and entropy at least $(1-O(\epsilon))E$. We may take $c\ge1/2$. All choices so far are fixed independently of $T$.

Use $X=T,Y=1$ for the rows, and $X=T^{3/4},Y=T^{1/4}$ for the plane. Both choices give
$$
S_x S_y=T^3,\qquad S_y\to\infty,\qquad S_y/S_x\to0.
$$
Subdivide the density cells into finitely many smaller cells of small diameter within narrow angular sectors, preserving null boundaries and discarding zero-measure cells. In each remaining cell $U$ of density $\rho_U$ **after** scaling, assign total multiplicity $\lfloor T\rho_U\omega(U)\rfloor$ among its primitive slots in all possible ways. By (4) and (5) the normalized log of the number of choices tends to the scaled entropy, independently of this fixed refinement.

In physical coordinates use the integer baseline vector $(B,1)$, with $B$ a nearest integer to $cb S_x$, and its negative. Round the other fixed vectors, apart from the marked reserve, componentwise after multiplication by $S_x,S_y$. Choose the reserve vector as the negative of the total of all the others, including the assigned primitive edges. It is integral. Uniformly over the choices, after returning to normalized coordinates this vector is arbitrarily close to its prescribed nonzero vertical vector, for a sufficiently fine fixed refinement and sufficiently large $T$. Indeed in each cell the error of the vector total is at most its diameter times the prescribed mass, plus $O_U(1/T)$ from rounding the mass. Summing yields the assertion. Consequently the spare sector of slope width $\gamma/2$ contains no vector except the baseline. The sector estimate after (3), taking sector boundaries away from fixed atoms, gives that the area of the resulting closed polygon before modifying its baseline differs from $(1-\kappa b^2)T^3$ by less than $(\kappa b^2/2)T^3$. For clarity, choose the sector width first to control internal determinants, then choose the cells fine enough to control the vector totals and to keep the perturbed reserve within its sector. The angular cut can be taken away from the finite atom set as the measures are closed.

Let $D$ be twice the area still to be added. It is an integer and satisfies
$$
\kappa b^2 T^3 \le D\le 3\kappa b^2 T^3.
$$
Replace the baseline by the three-edge chain through
$$
(0,0),\quad (x_1,-h),\quad (x_2,-h),\quad (B,1).
$$
Its added **doubled** area is $h(B+x_2-x_1)+x_2$. Choose
$$
h=\left\lfloor\frac{D}{1.4 B}\right\rfloor,\quad
m=\operatorname{nearest\ integer}\left(\frac{D-0.7 B}{h}-B\right),
\quad x_2=D-h(B+m),\quad x_1=x_2-m.
$$
Here $h\asymp S_y\to\infty$ and $h/B\to0$. Therefore $x_2/B=0.7+o(1)$ since the rounding costs at most $h/2$, and $m/B=0.4+o(1)$, so $x_1/B=0.3+o(1)$. The three directions are strictly ordered and in the spare sector: in normalized coordinates the absolute slopes are bounded by
$$
\frac{4(h+1)S_x}{B S_y}
\le \frac{12\kappa}{1.4 c^2}+o(1)<\gamma/2.
$$
They replace a single consecutive block in angular order, preserve closure, and give area exactly $A$. This works for **every** assignment in the cells and every large $T$ with $2T^3$ integral.

To check the count after passage to equivalence classes, all resulting polygons, after translation of a vertex to the origin, lie in a box of radius $O(T^2)$ by the uniform bound on normalized total length. Each equivalence class has only polynomially many placements in this box: prescribe the images of three affinely independent vertices. For a given placed polygon there are also only polynomially many candidate lists of added deterministic, reserve and cap vectors, since there are a fixed number of them and they have integer coordinates of size $O(T^2)$. Given these vectors and the polygon, subtract their contributions in each oriented primitive direction from the counterclockwise edge multiplicities. This recovers every cell assignment even if edges were merged. Thus all losses cost $O(\log T)$ in the logarithm.

Letting $\epsilon$ tend to zero and taking the supremum yields
$$
\liminf_{\substack{A\to\infty\\2A\in\mathbb N}} T^{-1}\log H(A)\ge\mathfrak c.
\tag{8}
$$
The [Bárány–Pach upper bound](https://www.renyi.hu/~barany/cikkek/48.pdf#page=2) now also gives $\mathfrak c<\infty$.

## 5. Upper bound including degenerating boxes

Use the planar lattice box lemma as stated in [Bárány's survey, §10](https://www.renyi.hu/~barany/cikkek/psurveyAMS.pdf#page=14): each class has a representative in an axis-aligned box $[0,a]\times[0,b]$ of integer side lengths $a\ge b\ge1$, $ab\le 6A$. Only an absolute constant in place of six is needed. There are polynomially many possible box sizes. In an upper-bound limsup sequence retain one box size at each $A$ carrying the most classes, and pass to a subsequence with $b/T$ converging in $[0,\infty]$. The total absolute horizontal and vertical variations of the edge sequence are at most $2a,2b$.

If $b/T\to0$ or $b/T\to\infty$, take $S_y=b$, $S_x=T^3/b$. Condition (6) holds with an absolute constant. In the first case (7) gives normalized log count tending to zero. In the second, $Y=b/T\to\infty$ and $X=T^2/b\to\infty$ since $b\le\sqrt{6}T^{3/2}$; (4) applies with the plane measure. In the remaining case $b/T\to\beta\in(0,\infty)$ take $S_y=T,S_x=T^2$, so $Y=1$ and (6) holds with a constant depending on $\beta$. This is the row measure in (4).

Fix a small $\epsilon>0$ and discard tails as in (7) at normalized log cost at most $\epsilon$ for all large $T$. Divide the remaining compact region away from the axes into finitely many disjoint small cells as in §4. For fixed truncation the total multiplicity there is at most $C' T$ by (6); hence there are only polynomially many choices of cell totals. Retain one choice carrying the most classes and pass to a subsequence on which the totals divided by $T$ converge to $m_U$ for each cell. The upper bound from (4) and (5) is
$$
\limsup T^{-1}\log H(A)
\le \epsilon+\sum_{U:\,\omega(U)>0}\omega(U)\mathcal E(m_U/\omega(U)).
\tag{9}
$$
The tails were counted independently for an upper bound; an actual realizing polygon is still available for the following step.

Set $\rho_U=m_U/\omega(U)$ on the positive-measure cells. Take a realizing polygon at a sufficiently large index. Keep as deterministic vectors all its normalized discarded edges, including any from zero-measure cells. There are finitely many for this index, which is enough in (3). Replace the positive-measure cells by $\rho\omega$. Their vector totals in each narrow angular sector have changed in norm, summed over sectors, by at most $C'$ times the maximal cell diameter plus $o(1)$, by the same cell estimate as for the lower bound. Add one vector, if necessary, to close the list; its length is bounded by the same error. All lengths are bounded in total by (6) up to this error. Therefore (2) and the sector comparison show that the new area lies in $[1-\epsilon,1+\epsilon]$ if the sector width and cell diameter were taken sufficiently small after truncation, and the index sufficiently large after passing to the subsequence. In applying the comparison to the retained deterministic vectors one can use identical boundary assignments for sectors, since those vectors do not move. The small final closing vector can be estimated separately by its length.

Scale down by $(1+\epsilon)^{-1/2}$ to obtain admissible data in (3), retaining at least that fraction of the displayed entropy. Combining with (9) gives
$$
\limsup T^{-1}\log H(A)\le\epsilon+\sqrt{1+\epsilon}\,\mathfrak c.
$$
Let $\epsilon\downarrow0$. This and (8) prove the exact-area assertion. Finally $N(A)$ is a sum over at most $2A$ positive half-integer areas. Bound it above by the uniform eventual estimate for $H$ and below by the largest admissible area term $H(\lfloor2A\rfloor/2)$. This proves (1).

## Scope

This proof treats affine lattice equivalence in the plane, not higher-dimensional volume classes, not fixed point counts, and not a relative asymptotic with lower-order factors. In particular it does not assert which of the two regimes in (3) gives the larger supremum.

The [arithmetic companion](ROW-EXCESS.md) proves that the row regime gives a strictly larger constant than the planar approximation, and establishes the typical minimum lattice-width scale.

The [scalar and cardinality companion](SCALAR-AND-CARDINALITY.md) reduces the constant to a one-dimensional maximum and proves the Liu–Zong limits for exact numbers of lattice points and centrally symmetric polygons.
