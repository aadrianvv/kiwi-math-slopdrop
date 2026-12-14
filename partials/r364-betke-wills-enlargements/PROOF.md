# Universal lattice-point enlargements: a planar criterion, finite bounds, and a projection obstruction

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Scope

The full classification in dimensions above two remains open here.

For a convex body $L\subset\mathbb R^n$ call $L$ **admissible** if
$$
 G(K):=\#(K\cap\mathbb Z^n)\ \le\ |K+L|\qquad\text{for every compact convex }K\subset\mathbb R^n. \tag{1}
$$
Here $|\cdot|$ denotes volume in the ambient space. Requiring $K$ to have interior is equivalent, by outer approximation. It is also equivalent to testing nonempty lattice polytopes of all dimensions: take the convex hull of $K\cap\mathbb Z^n$ when this set is nonempty. Translations of $L$ do not matter.

The problem of determining all such $L$ is attributed to U. Betke and J. M. Wills, *Stetige und diskrete Funktionale konvexer Körper* (1979), in [M. Henze, *A Blichfeldt-type inequality for centrally symmetric convex bodies*, p. 3, before Lemma 2.1](https://arxiv.org/pdf/1203.4075#page=3). That lemma supplies a class of sufficient examples via lattice tiles. We prove:

* **Exact criterion in the plane.** $L$ is admissible in dimension two if and only if $|L|\ge1$ and some translate $H$ of $L$ satisfies
  $$
           h_H(u)\ge\tfrac12\qquad(0\ne u\in\mathbb Z^n), \tag{2}
  $$
  where $h_H(u)=\max_{x\in H}u\cdot x$. This is a finite test.
* **Certified finite approximation in all dimensions.** The least admissible scale $\beta(L)=\min\{t>0:tL\text{ is admissible}\}$ admits finite lower and upper bounds of ratio at most $1+\epsilon$, $0<\epsilon\le1$. In addition to a finite linear test, it suffices to use lattice polytopes in a box of side $O_{n,r,R}(\epsilon^{-2})$ when $rB\subseteq L\subseteq RB$, where $B$ is the Euclidean unit ball. We give computable constants. For rational polytopes the finite tests are exact algebraic computations. This is not a finite equality decision for (1) in general.
* **An obstruction.** Every rational quotient must itself be admissible for the projected lattice with normalized measure. Yet in arbitrarily high dimensions even volume strictly larger than one together with admissibility of every proper positive-dimensional rational quotient is insufficient. Euclidean balls give examples.

We use the standard mixed volumes $V$ and intrinsic volumes $V_j$, normalized by
$$
 |K+tL|=\sum_{j=0}^n\binom nj t^j V(K[n-j],L[j]),
 \qquad
 |K+tB|=\sum_{j=0}^n\kappa_{n-j}t^{n-j} V_j(K)
$$
with $\kappa_i$ the volume of the Euclidean $i$-ball. We use mixed-volume monotonicity, the facet formula for $nV(K[n-1],L)$, and Minkowski's existence theorem for polytopes with prescribed facet areas. See R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Chapters 5 and 8.

## 2. The support test and the plane

Admissibility implies $|L|\ge1$ by taking a point. It also implies (2). In dimension one this is clear from the length condition. Suppose $n\ge2$ and no translation works. The inequalities in the translation variable $x$ are
$$
 x\cdot u\le h_L(u)-\tfrac12,\qquad H=L-x.
$$
Only primitive $u$ need be used. The constraints for the signed basis vectors already bound $x$, so a finite subsystem is infeasible. Farkas' lemma gives nonnegative weights on finitely many primitive normals with
$$
 \sum_u a_u u=0,\qquad \sum_u a_u(h_L(u)-1/2)<0.
$$
Add tiny equal positive weights to every signed basis vector, retaining strict negativity, and discard zero weights. By Minkowski's theorem there is a polytope with outer unit normals $u/\|u\|_2$ and facet areas $a_u\|u\|_2$: balance holds and the signed basis excludes containment in any closed hemisphere. Approximate the support numbers in the inequalities $u\cdot y\le b_u$ by rationals. The resulting polytopes converge, with the same facet normals and converging facet areas. Indeed each original facet has a relative interior point strict in all other inequalities, persisting under small perturbation after translating to the new plane; in that plane every compact subset of the relative interior persists, while all limit points stay in the original facet. Uniform boundedness follows from the basis inequalities. Thus strict negativity persists with weights equal to the new areas divided by normal lengths.

After clearing denominators of the vertices we obtain a full-dimensional lattice polytope $P$ with
$$
 nV(P[n-1],L)=\sum_{F}\frac{|F|_{n-1}}{\|u_F\|_2}\,h_L(u_F)
 < \frac12\sum_F \frac{|F|_{n-1}}{\|u_F\|_2},
$$
where $u_F$ are primitive. The right side is the second coefficient of the Ehrhart polynomial $G(kP)$, by the classical Ehrhart coefficient theorem (the facet lattice has covolume $\|u_F\|_2$). The volume terms of $G(kP)$ and $|kP+L|$ agree. Hence (1) fails for large integer $k$.

Conversely, in the plane assume $|L|\ge1$ and (2). For a lattice polygon $P$ the facet inequality just displayed now goes the other way, possibly with equality. Pick's theorem gives $G(P)\le |P|+2V(P,L)+1\le |P+L|$. A segment of lattice length $k$ in a primitive direction $v$ gives $k+1$ points and adds area $k(h_L(u)+h_L(-u))\ge k$ to $L$, with $u$ a quarter-turn of $v$. A point is immediate. This proves the planar equivalence; in dimension one length at least one suffices.

### Finite cutoff for (2)

Suppose $L\subseteq RB$, $R\ge1$. Set
$$
 R_*= (n+1)R,\qquad q_0=\lceil 8 nR_*\rceil,\qquad
 S=4q_0^n,\qquad \delta=1/S.
$$
Test all nonzero integer $u$ of sup norm at most $S$. A feasible $x$ has $\|x\|_2\le\sqrt n R$ by the signed basis tests, so $H=L-x\subseteq R_*B$. For every unit $\theta$, the pigeonhole principle applied to $0,\theta,\ldots,q_0^n\theta$ modulo the unit cube in a $q_0$-mesh gives $1\le q\le q_0^n$ and $u\in\mathbb Z^n$ with $\|q\theta-u\|_2\le\sqrt n/q_0$. This $u$ is nonzero and tested. Consequently
$$
 q h_H(\theta)\ge \tfrac12-R_*\sqrt n/q_0\ge\tfrac14.
$$
Thus $\delta B\subseteq H$ and all omitted constraints follow. The same cutoff works uniformly for every $L$ in the stated outer bound.

## 3. Calibrating the surface coefficient

The key to the approximation is that (2) exactly controls the surface-order term, not just for fixed dilates. We prove that, uniformly for $H$ as above satisfying (2) and $\delta B\subseteq H\subseteq R_*B$, there are computable $C,\rho\ge1$ depending only on $n,R$ such that
$$
 G(K)\le |K|+nV(K[n-1],H)+ C V_{n-2}(K+\rho B)
 \qquad(n\ge2). \tag{3}
$$
The necessity argument of Section 2 shows that (3) for all $K$ would itself force (2), up to translation, since the error is only of order $k^{n-2}$ on $kP$.

First produce finitely many primitive integer directions $v_i$ (repetition allowed) and nonnegative Lipschitz weights $w_i$ on the unit sphere such that
$$
 \sum_i w_i=1,\quad
 w_i(\nu)>0\ \Longrightarrow\ \nu\cdot v_i\ge\tau,\qquad
 \frac12\sum_i w_i(\nu)\nu\cdot v_i\le h_H(\nu). \tag{4}
$$
The directions, $\tau>0$, number of terms and Lipschitz bounds can be chosen uniformly and effectively.

Here are details. Use two kinds of open patches of the sphere.

1. For a primitive $v$, on $0<\nu\cdot v<2\delta$ the direction $v$ alone works.
2. For each primitive $u$ with $\|u\|_2\le1/\delta$, choose finitely many integer vectors $v$ with $u\cdot v=1$ whose convex hull contains the slice $\{z:u\cdot z=1,\ \|z\|_2\le 2R_*\}$. This is effective: take a lattice origin in the affine hyperplane, an integer basis of the kernel lattice, and the corners of a sufficiently large box in those coordinates. All these $v$ are primitive. Use the patch where $\nu\cdot v>0$ for every vector in this list. At a maximizer $y\in H$ of $u\cdot y$, the vector $y/h_H(u)$ lies in the displayed slice by (2). Its convex coefficients in the list give weights whose half-weighted vector lies in $H$, by $0\in H$ and $h_H(u)\ge1/2$.

These patches cover. A rational normal $u/\|u\|_2$ is covered by its second-type patch or, if $\|u\|_2>1/\delta$, by a first-type patch using $u\cdot v=1$. At an irrational direction the group of integer pairings is dense in $\mathbb R$ (otherwise the coordinates are all multiples of a common real number); a small positive pairing can be made primitive by division.

For an explicit terminating selection, enumerate first-type directions of length at most $N$, keeping all second-type lists. On each patch let $g$ be the minimum of the affine expressions required to be positive (including $2\delta-\nu\cdot v$ in the first type). Increase $N$ until $\max g>2/N$ everywhere on the sphere, with the maximum taken over patches. This is a finite real-algebraic test for rational input bounds and terminates by compactness. One may always round $R$ up to an integer. Divide the functions $(g-1/N)_+$ by their sum and multiply by the within-patch coefficients to get (4) with $\tau=1/N$. If there are $b$ patches and all vector lengths are bounded by $D\ge1$, each resulting weight has Lipschitz constant at most $(b+1)DN$, by the denominator bound $1/N$ and the fact each numerator is at most the denominator.

The local estimate below proves (3) by allocating the discrepancy at boundary crossings using (4). A detail essential for non-coordinate directions is that the integration cells must stay the **same** for all weights; in changed coordinates they become skew parallelepipeds.

## 4. Proof of the calibrated estimate

It suffices first to take $K$ a full-dimensional polytope without lattice points on its boundary. For each integer point $z$ integrate $\mathbf1_K(z)-\mathbf1_K(x)$ over the unit cube centered at $z$. The sum is $G(K)-|K|$. For almost all $x$ the integrand is the sum of the signed crossings on $[z,x]$, exits counted $+1$ and entries $-1$. There are at most two. The exceptional set is null: cones from $z$ through faces of codimension at least two have dimension at most $n-1$, and tangency at a facet interior requires the line to lie in the facet hyperplane. Endpoints on the boundary are also excluded. Weight each crossing by the $w_i$ of its own outer unit normal, so two nearby sheets are treated separately.

Fix one weight $w$ with direction $v$ and Lipschitz bound $L_w$. Complete $v$ to the last column of a unimodular matrix $A$, choose an integer $d\ge1$ bounding the Euclidean operator norms of $A$ and $A^{-1}$, and change coordinates to $A^{-1}K$ with base and height $(y,s)\in\mathbb R^m\times\mathbb R$, $m=n-1$. The centers are still integer and the unit-volume integration cell is now
$$
 E=A^{-1}[-1/2,1/2]^n.
$$
Use the constants
$$
 T=2nd,\quad M=d/\tau+2,\quad J=\max(1,2d^2 L_w),\quad U=4Tn(M+2).
$$
Thus $E\subset[-T/2,T/2]^n$. A facet with positive weight has transformed normal $A^T\nu/\|A^T\nu\|_2$ with last coordinate at least $\tau/d$. It lies on the upper graph $s=f(y)$ over the base projection $D$ of $A^{-1}K$, with slope $p$ of Euclidean norm at most $d/\tau$. The weight as a function of graph slope is
$$
 W(p)=w\left(\frac{A^{-T}(-p,1)}{\|A^{-T}(-p,1)\|_2}\right);
$$
its Lipschitz constant is bounded by $J$ since the denominator is at least $1/d$.

### Local comparison in a column

Introduce the concave, globally $M\sqrt m$-Lipschitz function
$$
 F(y)=\min_{\|p\|_\infty\le M}
       \big(h_{A^{-1}K}((-p,1))+p\cdot y\big).
$$
It majorizes $f$ on $D$. At any $y\in D$ where $p$ supports $f$ from above on $D$ and $\|p\|_\infty\le M$, equality holds and $p$ is also a supporting slope for $F$. For $a\in\mathbb Z^m$ put
$$
 Q_a=a+[-T,T]^m,\qquad
 \omega_a=\operatorname{diam}\bigcup_{y\in Q_a}\partial^+F(y),
$$
using Euclidean diameter and the slopes of supporting affine majorants. On $\operatorname{int}D$ let $\psi(y)$ be $W$ of the first active upper facet slope in a fixed ordering, and set it to zero elsewhere. Write $w_a=\psi(a)$.

Call a column active if some upper facet plane is active over $Q_a\cap D$ with slope $p_0$ satisfying $W(p_0)>0$. Otherwise its weighted contribution and $\psi$ on $Q_a$ vanish. In an active column every positively weighted crossing lies on the graph of $F$ over $Q_a$. There are at most $U$ potentially contributing integer heights $k$ at that base center: the graph height range is at most $2TMm$, and the cell offsets have height at most $T/2$.

If the column is active and $\omega_a<1$, then $Q_a\subset\operatorname{int}D$, $f=F$ there and every active upper facet slope belongs to $\partial^+F$ at its points. Indeed on $D$ the graph is a minimum of the finitely many upper facet planes. Along any segment from the point with slope $p_0$ to another point of $D\cap Q_a$, one can follow the active planes successively and interpolate slopes at ties, where every convex combination supports. At the endpoint one can similarly reach any active upper slope. A point on $\partial D$ would allow continuation to unbounded slopes by subtracting positive multiples of an outer normal to $D$. Thus if the cube met $\partial D$ or any slope of sup norm at least $M$, some supporting slope of sup norm exactly $M$ would occur along such a segment. It would belong to $\partial^+F$ and have distance at least $M-\|p_0\|_\infty\ge2$ from $p_0$, a contradiction. This proves the assertion. In particular for every column meeting $D$,
$$
 |\psi(y)-w_a|\le J\omega_a\qquad (y\in Q_a), \tag{5}
$$
using also the trivial bound one when $\omega_a\ge1$.

Let $D_a$ denote the signed weighted discrepancy from all centers $(a,k)$. We claim
$$
 D_a\le w_a\int_E \{F(a+z')-z_n\}\,dz + 4 UJ\omega_a
 \qquad(Q_a\cap D\ne\varnothing), \tag{6}
$$
where $z=(z',z_n)$ and braces denote fractional part. This is immediate in an inactive column or when $\omega_a\ge1$, since $|D_a|\le2U$. Otherwise freeze the weight on **all upper crossings**, including zero-weight ones, at $w_a$. All upper crossings now have the same height-range bound, so the error is at most $2UJ\omega_a$. Their unweighted signed count is the indicator difference for the hypograph of $F$: throughout the segment the base stays inside $D$, and upper facet signs agree with the hypograph signs. The integrated sum over $k$ is therefore
$$
 \int_E\big(\lfloor F(a)\rfloor-\lfloor F(a+z')-z_n\rfloor\big)\,dz .
$$
Indeed the two indicators are $k\le F(a)$ and $k\le F(a+z')-z_n$; no center lies on the graph and terminal ties have measure zero. At $a$ take any supporting slope $p_a$ of $F$. Comparison with supporting slopes at $a+z'$ gives
$$
 |F(a+z')-F(a)-p_a\cdot z'|\le\omega_a\|z'\|_2.
$$
By central symmetry of $E$ the linear and $z_n$ terms integrate to zero. Discarding $-\{F(a)\}$ proves (6).

### Relabel only the fractional parts

Reduction modulo the integer lattice sends normalized Lebesgue measure on $E$ to uniform measure on $[-1/2,1/2)^n$, since $A$ is unimodular. For almost every $z\in E$ write $z=q+\ell$ with $q$ in that standard cube and $\ell$ integral, $\|\ell\|_\infty\le T$. At this fixed $z$,
$$
 \sum_a w_a\{F(a+z')-z_n\}
 =\sum_a w_a\{F(a+\ell'+q')-q_n\}.
$$
Replace $w_a$ by $w_{a+\ell'}$ before reindexing. By (5), the error is bounded by $J\sum'\omega_a$, where the prime restricts to $Q_a\cap D\ne\varnothing$; both weights vanish otherwise. This works because the fractional parts are bounded by one, irrespective of the graph heights. After reindexing and integration, the standard-cube last coordinate averages each fractional part to $1/2$. Also (5), applied on the standard base cubes, gives $\sum_a w_a\le\int_D\psi+J\sum'\omega_a$. Thus (6) yields
$$
 \sum_a D_a\le \tfrac12\int_D\psi(y)\,dy+8 UJ\sum'\omega_a. \tag{7}
$$
The integral is $\sum_F |F|_{n-1} w(\nu_F)(\nu_F\cdot v)$ over the original facets of $K$. Indeed applying $A^{-1}$ scales facet area by $\|A^T\nu_F\|_2$ since $|\det A|=1$, and projection onto the base scales the resulting upper facet by $(\nu_F\cdot v)/\|A^T\nu_F\|_2$. Facets with nonpositive pairing have zero weight.

### Summing the oscillations

For $g=-F$, subtract a supporting affine function at $a$ to get a nonnegative convex function $g_0$ vanishing there. If $p$ supports $g_0$ from below at $x\in Q_a$, then
$$
 T|p_j|\le\max_\pm g_0(x\pm T e_j)\le\max_{\eta\in\{-1,1\}^m}g_0(a+2T\eta).
$$
The last inequality uses convexity on $a+[-2T,2T]^m$. Hence
$$
 \omega_a\le \frac{2\sqrt m}{T}\sum_{\eta\in\{-1,1\}^m}
 [g(a+2T\eta)+g(a-2T\eta)-2g(a)].
$$
The second differences are nonnegative. For fixed $\eta$, on an integer line $a+\mathbb Z\eta$, their sum over any finite set is at most $2(2T)^2 M m$: separate into $2T$ residue classes and telescope on containing intervals, since the step-$2T\eta$ first differences have absolute value at most $2TMm$.

For $m>1$ label such lines by the integer vectors
$$
 P_\eta(y,s)=(y_i-\eta_i\eta_m y_m)_{i<m}.
$$
The labels coincide exactly for centers on the same line in the base. The labels for $Q_a\cap D\ne\varnothing$ lie within sup distance $2T$ of $P_\eta A^{-1}K$. Disjoint-interior unit cubes about the labels thus lie in
$$
 P_\eta A^{-1}(K+\rho B),\qquad \rho=(2T+1)nd,
$$
because $P_\eta$ acts as the identity on the first $m-1$ coordinates. The $(n-2)$-volume here is at most $(nd)^{n-2}V_{n-2}(K+\rho B)$: factor the map through orthogonal projection off its kernel, then use its norm bound $nd$. A $j$-dimensional orthogonal projection of any convex body $A_0$ has volume at most $V_j(A_0)$: the coefficient of $t^{n-j}$ in $|A_0+tB'|$ for the perpendicular unit ball $B'$ is the projected volume times $\kappa_{n-j}$ by Fubini over the fibers, and is bounded by the coefficient with $B$ by mixed-volume monotonicity. For $m=1$ the line count is one directly. We get
$$
 \sum'\omega_a\le 16 T M n^2\,2^m(nd)^{n-2} V_{n-2}(K+\rho B). \tag{8}
$$

Sum (7) over the finitely many weights. By (4) and the facet formula, the main terms are at most $nV(K[n-1],H)$. For (3) take the largest $\rho$ and for $C$ sum $8 UJ$ times the scalar coefficient in (8) over the weights, increasing to at least one. All constants are computable from $n,R$ alone using the uniform bounds above. For general $K$ take outer polytopes containing $K$ in their interiors and contained in $K+\epsilon B$ as $\epsilon\downarrow0$, for instance convex hulls of closed mesh cubes meeting $K$. Only finitely many lattice points lie in $K+B$, so eventually the count is unchanged and no boundary lattice points occur. Continuity of mixed and intrinsic volumes proves (3).

## 5. A finite approximation theorem

Suppose $n\ge2$ and $0<r\le1\le R$, with $rB\subseteq L\subseteq RB$. Write $C,\rho$ for the effective constants in (3), and set
$$
 A_0=1+\frac{n C(1+\rho)^{n-2}}{2r},\qquad
 W_0=(n+1)A_0+2R,\qquad
 M_0=4nR(1+W_0/r).
$$

**Finite-test lemma.** Let $0<\epsilon\le1$. Assume that $L$ passes (2) up to translation and that (1) holds for every lattice polytope contained in $[0,M]^n$, all dimensions allowed, where $M\ge M_0\epsilon^{-2}$. Then $(1+\epsilon)L$ is admissible.

**Proof.** Let $s$ be the inradius of $K$. First suppose $s\ge A_0/\epsilon$. Translate the inball center to zero. Then
$$
 V_{n-2}(K+\rho B)\le (1+\rho)^{n-2}V_{n-2}(K),
 \qquad
 \pi V_{n-2}(K)\le \frac{n-1}{s} V_{n-1}(K).
$$
Indeed $s\ge1$ and $sB\subseteq K$; for the second inequality replace one copy of $B$ by $K/s$ in $\binom n2 V(K[n-2],B,B)$. Moreover $nV(K[n-1],L)\ge2rV_{n-1}(K)$. It follows that the error in (3) is at most $\epsilon nV(K[n-1],L)$. Mixed volumes are translation invariant and all remaining coefficients of the Minkowski polynomial are nonnegative, so $G(K)\le |K+(1+\epsilon)L|$.

Otherwise $K$ has width at most $(n+1)s$ in some direction. For a lower-dimensional set take a perpendicular direction. In full dimension center a largest inball at zero. The unit contact normals have zero in their convex hull: otherwise one could move the center slightly to increase all contact clearances, with the remaining normals controlled by compactness outside a neighborhood of the contacts. By Carathéodory take a balancing convex combination of at most $n+1$ normals. A normal of weight $\lambda\ge1/(n+1)$ has opposite support at most $(1-\lambda)s/\lambda$ by the other contact inequalities, giving the width bound.

Hence $K+L$ has width at most $W_0/\epsilon$ in that direction. Adding a segment of length $2\epsilon r$ along it inside $\epsilon L$, and using the perpendicular projection area times the width as an upper bound for $|K+L|$, gives
$$
 |K+(1+\epsilon)L|\ge (1+2r\epsilon^2/W_0)|K+L|. \tag{9}
$$

Cut $K$ by closed cubes of side $M$ in a uniformly translated grid of period $M$ in every coordinate. Almost surely no lattice point of $K$ lies on a cut. Let $K_i$ be the nonempty pieces; each satisfies $G(K_i)\le |K_i+L|$ by the finite test. Indeed if it has lattice points, translate their convex hull by the integer vector of negative coordinate minima to put it in the test box. For every $x$ the number of enlarged pieces containing it is zero outside $K+L$, and otherwise at most the number of grid cubes meeting $x+[-R,R]^n$. This last count has mean $(1+2R/M)^n$, by independence and the one-dimensional mean number of cuts in a length-$2R$ interval. Consequently
$$
 G(K)\le\mathbb E\sum_i |K_i+L|
 \le(1+2R/M)^n |K+L|
 \le(1+4nR/M)|K+L|
 \le |K+(1+\epsilon)L|
$$
by $M\ge4nR$, the elementary exponential estimate and (9). This proves the lemma.

**Computing the bounds.** Now take any known $0<r\le1\le R$ for $L$ as above. Put $a=1/(2R)$ and $b=n/r$. Then $a\le\beta(L)\le b$: the lower bound is the volume test and for the upper bound $bL$ contains the centered unit cube, so the unit cubes around all lattice points of $K$ suffice. Continuity and monotonicity in the scale give attainment. For all $t\in[a,b]$ use the uniform bounds $ar B\subseteq tL\subseteq bR B$. Compute the support cutoff and $M_0$ with **these uniform radii**. For integers $M\ge M_0$ let $\beta_M$ be the smallest $t\in[a,b]$ passing the finite support test and all lattice-polytope tests in $[0,M]^n$. The lemma gives
$$
 \boxed{\quad \beta_M\le\beta(L)\le (1+\sqrt{M_0/M})\beta_M.\quad} \tag{10}
$$
This specifies finite certificates to any prescribed relative accuracy. For rational polytopes choose rational radii after an interior translation; the support constraints in $(x,t)$ are linear, and all test polytopes are convex hulls of subsets of a finite grid. Their volume polynomials in $t$ can be computed by interpolation from rational polytope volumes and the resulting one-variable inequalities by real root isolation. Only the universal constants need the auxiliary sphere-cover search of Section 3, which is independent of the test bodies. No efficient running time is claimed.

## 6. Heredity is necessary but insufficient

If $U$ is spanned by lattice vectors, let $\pi$ project orthogonally to $U^\perp$, and $\Lambda=\pi\mathbb Z^n$. Admissibility of $L$ implies
$$
 \#(P\cap\Lambda)\le |P+\pi L|/\det\Lambda
 \qquad(P\subseteq U^\perp\text{ compact convex}). \tag{11}
$$
Indeed take a basis of $U\cap\mathbb Z^n$ and extend it to an integer basis (the sublattice is primitive). In these coordinates the quotient becomes the last coordinates with lattice $\mathbb Z^{n-\dim U}$, and the change to these quotient coordinates multiplies volume by $1/\det\Lambda$. Test the product of a quotient lattice polytope with $[0,N]^{\dim U}$ in the first coordinates. Divide by $N^{\dim U}$ and let the integer $N\to\infty$. The count converges after normalization to the quotient count; on the projected sum every fiber contains a translate of the box and lies in a box of side $N+O_L(1)$, proving (11). The integer-hull reduction gives the general case.

Let $B_d$ denote the Euclidean unit ball in dimension $d$, $r_d=\kappa_d^{-1/d}$, and $R_d=\beta(B_d)$. We have $R_d\ge r_d$ and $R_d\le R_{d+1}$ by coordinate projection. We first prove
$$
 R_d>(1+\eta) r_d\qquad\text{for all sufficiently large }d \tag{12}
$$
for some absolute $\eta>0$. We use crosspolytopes, classical examples against the original Wills bound; see [Betke–Henk, *Intrinsic volumes and lattice points of crosspolytopes*, §3](https://page.math.tu-berlin.de/~henk/preprints/betke%20henk%26intrinsic%20volumes%20and%20lattice%20points%20of%20crosspolytopes.pdf#page=4). The comparison needed here is with the volume-normalized parallel ball, not the unweighted Wills sum.

For $1\le h\le d$,
$$
 \frac{\kappa_{h-1}}{\kappa_h}
 =\frac{\Gamma(1+h/2)}{\sqrt\pi\,\Gamma((h+1)/2)}
 \le\sqrt{\frac{h+1}{2\pi}},
 \qquad
 r_d\ge\sqrt{\frac{d}{2\pi e}}.
$$
The first bound is Cauchy–Schwarz in the gamma integral; the second follows by integrating the standard Gaussian over the ball of radius $\sqrt d$ and bounding its density below there. Telescoping gives $\kappa_{d-j}r_d^{d-j}/(\kappa_d r_d^d)\le3^j$ for every $j$. For any compact convex $K$ and $s\ge1$ the Steiner formula therefore gives
$$
 |K+s r_d B_d|\le s^d\,\mathcal W(3K),\qquad
 \mathcal W(A)=\sum_j V_j(A)
 =\int_{\mathbb R^d}e^{-\pi\operatorname{dist}(x,A)^2}\,dx .
$$
For the integral identity, integrate the parallel volumes against $2\pi t e^{-\pi t^2}\,dt$ on the positive half-line; each term $\kappa_h t^h$ integrates to one. In particular $\mathcal W$ is multiplicative on Cartesian products by Fubini.

For $A_d=\operatorname{conv}\{\pm e_i:1\le i\le d\}$, $G(A_d)=2d+1$. The density $e^{-\pi\|x\|_2^2}$ defines a random vector $X$, and
$$
 \mathcal W(3A_d)\le\mathbb E e^{6\pi\|X\|_\infty}
 \le (2d)^{1/p} e^{9\pi p}\qquad(p\ge1).
$$
The first inequality expands the squared distance, discards a nonpositive quadratic term in the maximizing point and uses $h_{A_d}(x)=\|x\|_\infty$. For the second, bound the first moment by the $p$-norm and bound the maximum of the $2d$ signed exponentials by their sum at the $p$th power, using the one-dimensional Gaussian integral. Taking $p=\sqrt{\log(2d)}$ for large $d$ gives $\mathcal W(3A_d)=o(d)$. Choose a fixed $k$ so large that $\mathcal W(3A_k)<G(A_k)$, then $\eta>0$ so small that $(1+\eta)^k\mathcal W(3A_k)<G(A_k)$. In dimension $d=mk+j$, $0\le j<k$, take $K=A_k^m\times\{0\}^j$. The bounds above show
$$
 |K+(1+\eta)r_d B_d|\le (1+\eta)^j
 \big((1+\eta)^k\mathcal W(3A_k)\big)^m<G(A_k)^m=G(K)
$$
for sufficiently large $m$. This proves (12).

Since $R_d$ is unbounded, there are arbitrarily large $d$ with $R_d>R_{d-1}$, and then by (12) one may take
$$
 \max(R_{d-1},r_d)<s<R_d,\qquad L=sB_d.
$$
This $L$ has volume greater than one and is not admissible. Nevertheless (11) holds for every rational quotient of dimension $1\le j<d$. Indeed its projected lattice $\Lambda$ contains the sublattice generated by any $j$ independent projected coordinate vectors. The map $A:\mathbb R^j\to U^\perp$ with these vectors as columns is a Euclidean contraction, since it is an isometric inclusion followed by orthogonal projection. Because $s\ge R_j$, the body $A(sB_j)$ is admissible for this sublattice with normalized volume, and is contained in the projected $s$-ball. Sum the bound over translates by representatives of $\Lambda/A\mathbb Z^j$ to obtain (11) with the right determinant. In fact one could reduce $s$ slightly and still satisfy every proper quotient test and the volume test. Thus even their joint strict version does not decide (1).
