# A two-face relay for generic triangulated surfaces in three dimensions

**Theorem.** Take a finite union of nondegenerate triangular patches in $\mathbb R^3$, with pairwise nonparallel supporting planes. Choose two of the triangles $H,S$ sharing an entire edge, with endpoints $A,B$ and respective opposite vertices $C,D$. Suppose

1. the intersection lines in the plane of $H$ cut out by **all** the other planes (including $S$) are pairwise nonparallel;
2. $C+D-A-B$ is transverse to every other plane.

Then the union, with two-dimensional Hausdorff measure, admits a Riesz basis of exponentials. In particular this holds for generic realizations of every simplicial convex $3$-polytope. No other triangle need be incident with $H$ or $S$.

Planes are identified with their patches when taking restrictions. Intersections have zero area; fixed positive Jacobians and densities bounded above and away from zero do not affect a Riesz basis. We use parameter area. Write $e(s)=\exp(2\pi\mathrm i s)$. Constants may depend on the fixed surface.

## 1. Geometry and reference slots

Use affine square coordinates $(s,t)$ sending $A,B,C,D$ to $(0,0),(1,1),(1,0),(0,1)$, respectively. Their common kernel direction is $C+D-A-B$. The two triangles $H,S$ map to $s\ge t$, $s\le t$ in the unit square. Thus the usual Fourier basis on the square gives actual exponentials on $H\cup S$ whose restrictions to each remaining triangle are Bessel with bounds independent of all deletions: the projection has invertible linear part on each such plane, giving separated frequencies there. Generally a bounded number of frequencies per unit ball gives a Bessel bound on any fixed bounded patch, by majorizing its indicator by a smooth cutoff and applying Schur to the rapidly decaying Fourier kernel.

Call each remaining triangle $T$ a target plane. Its reference slots are
$$
     e(ju+kv)-e(ku+jv),\qquad j<k\text{ integers},
$$
where $0\le u\le v\le1$ are affine triangle coordinates. These are an orthonormal basis by antisymmetric extension across the diagonal to the square. Take the direct sum of the reference systems. All triangle slots outside $H,S$ will be targeted, each by a different block. A finite set of **individual** square Fourier slots will be reserved for each block; all other square slots use their direct ambient exponentials above.

For fixed $T$, use independent affine coordinates $x,y,z$ with $H:x=0$, $S:y=0$, $T:z=0$. Independence of their linear parts follows from hypothesis 1. Along $x=y=0$ we have $s=t$; normalize $z$ so that $s=t=z+\rho$ there. Thus for constants $a\ne b$, $c\ne d$,
$$
        s=ax+cy+z+\rho,\qquad t=bx+dy+z+\rho .
$$
We have $ad-bc\ne0$ by hypothesis 2. We may assume $a\ne0$ by replacing $(s,t)$ with $(1-t,1-s)$ and renormalizing $z,\rho$ if necessary. This merely permutes and reflects the same square Fourier slots, and can be done separately for each $T$. In particular the linear part of $z+ax$ is parallel to **no** target-plane normal: for $T$ use $a\ne0$, for other targets use hypothesis 1.

Fix one slot of $T$, and write its two phases as
$$
    \alpha_i=A_i x+B_i y+C_i,\qquad i=1,2 ,
$$
on the target $z=0$, in the order $ju+kv,ku+jv$. The values $C_i$ at the triple intersection are arbitrary; in particular this point need not be a vertex.

## 2. A scalar or two-component harmonic transfer on $S$

Use the following fixed choices depending only on the target plane:
* If $\rho\notin \frac12\mathbb Z$, take $p\in\{2,3\}$ such that $2p\rho\notin\mathbb Z$ and take $M=\{0\}$. Such a $p$ exists since $\gcd(4,6)=2$.
* Otherwise take $p=2$, $M=\{0,1\}$.

Fix a common large integer $N$, and use
$$
      I=\{(n,m):-N\le n\le N,\ m\in M\}.
$$
For large integer centres $K,L$ to be chosen, let the $S$ readings be the square Fourier slots with indices $(K+pl,L+h)$, $(l,h)\in I$. Considering only the $S$ half of these integrals, define the matrix $P$ of readings of the model functions $e((K+pn)s+(L+m)t)$, $(n,m)\in I$, and the vector $b'$ of readings of $e((K+1)s+Lt)$. Neither depends on $K,L$. Put $r=P^{-1}b'$.

**Claim.** $P$ and $P^{-1}$ are bounded independently of $N$, $\|r\|_2=O(1)$, and for certain constants $\kappa_m$,
$$
 \sum_{1\le |n|\le N,\ m\in M}\left|r_{n,m}-\frac{\kappa_m}{n}\right|=O(1).
 \tag{1}
$$
In the scalar case $\kappa_0\ne0$; in the two-component case $\kappa_0,e(\rho)\kappa_1$ are real-linearly independent.

Indeed define
$$
 F_{hm}(t_0)=\int_{t_0}^{1} e((m-h)t)\,dt,\qquad
 G(\theta)=p^{-1}\sum_{l=0}^{p-1}F((\theta+l)/p),\qquad
 b(\theta)=p^{-1}\sum_{l=0}^{p-1}F((\theta+l)/p)e_0 e((\theta+l)/p)
$$
on $0\le\theta\le1$, where $e_0$ is the coordinate vector at $m=0$. By splitting the $s$ integral, $P$ is the finite Fourier compression of multiplication by $G$, and $b'$ the corresponding truncated Fourier coefficients of $b$. The $l=0$ summand in $G$ includes the Gram integral on $[1/p,1]$ of the distinct functions $e(mt)$, so $G$ is uniformly positive definite. The vector function $G^{-1}b$ is smooth on the closed interval. Its nonzero-index Fourier coefficients are $\kappa/n+O(n^{-2})$ by integration by parts twice, with
$$
        \kappa=\frac{(G^{-1}b)(0)-(G^{-1}b)(1)}{2\pi\mathrm i}.
$$
The discarded $\ell^2$ tail is $O(N^{-1/2})$, and boundedness of multiplication by $G$ and of the compressed inverse gives the same $\ell^2$ error for the retained coefficients versus $r$. Cauchy–Schwarz proves (1).

In the scalar case $(G^{-1}b)(1)$ is a convex combination of $e(l/p)$, $1\le l\le p-1$, with positive weights. At $0$ this average is mixed with $1$ in a strictly positive proportion. For $p=2$ and $M=\{0,1\}$,
$$
 G(0)=\tfrac12\begin{pmatrix}3/2&-\mathrm i/\pi\\ \mathrm i/\pi&3/2\end{pmatrix},
 \qquad G(1)=G(0)-I_2/2 .
$$
Here $b(1)=-G(1)e_0$ and $b(0)=b(1)+e_0/2$, so $2\pi\mathrm i\kappa=G(0)^{-1}e_0$. Its entries have nonzero purely imaginary ratio, proving the claim since $e(\rho)=\pm1$.

## 3. Assigning the two target phases and a parking option

For each $(n,m)\in I$ independently we may select $\iota(n,m)$ equal to 1, 2 or 0; the last means parking. We can make these choices so that, with $\sigma_1=1,\sigma_2=-1$,
$$
  e(-C_i)\sum_{\iota(n,m)=i} r_{n,m} e((pn+m)\rho)
     =\sigma_i\,\eta\log N+O(1),\qquad i=1,2 ,
 \tag{2}
$$
where $\eta>0$ depends only on the target plane, and the error is uniform in its slot. The term $n=0$ can be parked.

In the scalar case use positive $n$ only, assigning $i=1,2$ with probabilities
$$
     \tfrac14+\Re(\zeta_i e(-pn\rho)),\qquad
     \zeta_i=2\sigma_i\eta\, e(C_i)/\kappa_0 ,
$$
parking all unused indices. Take $\eta$ small so both $|\zeta_i|\le1/8$. The expected value of the left side in (2) has the claimed form: use (1) and boundedness of the partial sums of $\sum_{n\ge1}e(\omega n)/n$ for $\omega=p\rho,2p\rho$ by geometric summation and partial summation. The only logarithmic term is the one containing $\zeta_i/2$.

In the two-component case $e(pn\rho)=1$. Expand $\sigma_i\eta e(C_i)$ in the real basis $\kappa_0,e(\rho)\kappa_1$, with real coefficients $d_{i,m}$, all of absolute value at most $1/4$ by taking $\eta$ sufficiently small. For index $(n,m)$ with $n\ne0$, assign $i$ with probability $\max(0,\operatorname{sign}(n)d_{i,m})$, parking the rest. The two harmonic sums from (1) have opposite signs, giving again the required expectations.

In both cases the sum of the two variances is at most $2\|r\|_2^2=O(1)$ by independence between indices. A deterministic assignment with the asserted bounded errors exists. Nothing here assumes a relation between $C_1,C_2$ or rationality of the intersection point.

## 4. Actual columns and the $H$ transfer

For each index $j'=(n,m)$ write
$$
     U_{j'}=K+pn,\qquad V_{j'}=L+m,\qquad Z_{j'}=U_{j'}+V_{j'} .
$$
Let $(\widetilde A,\widetilde B,\widetilde C)$ be $(A_i,B_i,C_i)$ for assignment $i=1,2$; for a parked index take $(P_{j'},B_1,C_1)$ with a separate very large real $P_{j'}$ chosen later. Include **two** actual columns at every index, with affine phases
$$
 \begin{split}
   Y_{j'}&=\widetilde A x+\widetilde B y+\widetilde C+Z_{j'}z,\\
   Q_{j'}&=(aU_{j'}+bV_{j'})x+\widetilde B y+\widetilde C+Z_{j'}z .
 \end{split}
 \tag{3}
$$
They have identical traces on $H$. On $S$ the second trace is precisely
$$
 e(Q_{j'})=d_{j'}e(U_{j'}s+V_{j'}t),\qquad
 d_{j'}=e(\widetilde C-Z_{j'}\rho).
$$
Write $\Delta=\operatorname{diag}(d_{j'})$. Include one extra column $X$ with phase
$$
    (K+1)s+Lt+P_*y
$$
where $P_*$ is another very large real. On $S$ it has readings $b'$. On $T$ every nonparked $Y$ is its assigned target phase.

Besides the $|I|$ slots already specified for $S$, reserve $|I|$ square slots for the $H$ readings of the $Y$'s (equivalently of the $Q$'s), considering only the $H$ half of these integrals. These latter slots can be chosen so the resulting square matrix $J$ has bounded inverse in terms of **fixed $N$**, independent of the target slot and centres. Indeed in $(y,z)$ on $H$ the frequencies are $(\widetilde B,Z_{j'})$; their second coordinates are distinct integers since $m$ ranges over distinct residues modulo $p$. Their images in square frequency coordinates stay uniformly separated.

For clarity, any fixed number of uniformly separated frequencies has a uniform positive Gram lower bound on a fixed patch with nonempty interior. Otherwise in a failing sequence take a subsequence so each pair difference either converges or escapes to infinity. The limiting Gram matrix is block diagonal by Riemann–Lebesgue, with positive definite blocks by independence of distinct exponentials on an open set (restrict to a generic line and use a Vandermonde matrix). Moreover a modulated indicator of the fixed half-square has uniformly small Fourier tail outside a sufficiently large box about its frequency: reduce modulation modulo $\mathbb Z^2$ and use compactness in $L^2$. The union of these boxes has bounded cardinality for fixed $N$ and retains half the lower bound for sufficiently large radius. Cauchy–Binet supplies an individual $|I|$-row minor with determinant bounded away from zero, hence the required $J$. Its slots lie within bounded distance, depending on $N$, of the respective modulation frequencies on $H$.

## 5. Square inversion inside a block

For data $w_H,w_S$ at the two sets of reserved slots and a scalar triangle datum $u'$, set
$$
   z_*=\frac{u'}{\eta\log N\, e((K+L)\rho)},\qquad
   z_Q=\Delta^{-1}(P^{-1}w_S-rz_*),\qquad
   z_Y=J^{-1}w_H-z_Q .
 \tag{4}
$$
Use these raw coefficients on the columns $X,Q,Y$, respectively. This is a square change with dimension $2|I|+1$, uniformly bounded together with its inverse in terms of $N$. The main readings are exactly $J(z_Y+z_Q)=w_H$ and $P\Delta z_Q+b'z_*=w_S$. Contributions not included in these main readings will be made arbitrarily small in §6.

When $w_H=w_S=0$ the raw norm is $O(|u'|/\log N)$. The nonparked $Y$ columns on $T$ yield the desired alternating slot times $u'$ with coefficient errors $O(|u'|/\log N)$ by (2). In aggregate over the targets on this plane these errors have synthesis bound $O(1/\log N)$ because the two families of planar terms are Bessel by restriction from the square. For general $w$ the contribution of the nonparked $Y$'s to $T$ is bounded in terms of $N$ by the same argument. These estimates are made separately from the other Bessel bounds below.

## 6. Separating the readings and placing the blocks

Here and below frequencies in a plane mean linear parts in its own coordinates. Ignore affine constants in decay and spacing estimates. For fixed target slot and $N$, take $(K,L)$ along a sufficiently generic integral ray $(K,L)=k(r_1,r_2)$, with $k$ a large positive integer. Require $r_1+r_2\ne0$, $ar_1+br_2\ne0$, $cr_1+dr_2\ne0$. Also require that the linear part of
$$
     (ar_1+br_2)x+(r_1+r_2)z
$$
be parallel to no target normal. These are finitely many proper lines to avoid, since $a\ne b$. Denote by $v_H,v_S$ the square frequencies of $z$ on $H,S$. They are different: $v_H$ solves $v_1+v_2=1,\ cv_1+dv_2=0$, and $v_S$ solves $v_1+v_2=1,\ av_1+bv_2=0$, and $ad-bc\ne0$.

The $H$ reserved slots are within bounded distance for the fixed slot and $N$ of $(K+L)v_H$, the $S$ slots of $(K,L)$. Both sets escape, and their distance tends to infinity by $cr_1+dr_2\ne0$. Thus the slots are distinct and fresh for late $k$. The $Y,Q$ traces on $H$ are centred at $(K+L)v_H$ up to bounded errors; the $Q$ traces on $S$ at $(K,L)$. The nonparked $Y$ traces on $S$ are centred at $(K+L)v_S$, escaping both sets of readings. The parked $Y$ traces on $S$ and $X$ on $H$ can be sent arbitrarily far from both sets by taking the individual $P_{j'},P_*$ sufficiently large after fixing $k$; their main readings are unaffected. By Riemann–Lebesgue on the two half-squares, all omitted same-block readings in (4) can therefore be made arbitrarily small. The bounds hold uniformly in the choice of Fourier minor within the boxes of §4.

Enumerate the target slots. At each step impose also arbitrarily small raw interactions with the reserved slots of the previous blocks in both directions. New columns escape on both halves of the square and thus test small against earlier slots. The finitely many earlier columns have square-summable square Fourier readings, so they test small at all escaping new slots. Require the total sum of squared new errors, including the omitted same-block entries, to be at most $\tau^2 2^{-l}$ at step $l$, for any preassigned $\tau>0$. This gives a Hilbert–Schmidt bound $\tau$ on the aggregate raw error in the reserved rows.

For the other estimates consider, on **each** plane, the full raw columns except for the nonparked $Y$'s on their own target plane. They are Bessel with bounds independent of $N$. Within a block:
* Nonparked $Y$'s on every plane except their own have a bounded number of arithmetic progressions with fixed nonzero step from $p z$ (one per assignment and transverse index).
* The $Q$'s on every plane have the same property with step $p(z+ax)$. Its linear part is nonzero on $H,S$ and on every target by §1. The parked assignment uses the same fixed $\widetilde B,\widetilde C$ as assignment 1.
* Parked $Y$'s on $H$ have step from $p z$; on all other planes space them individually by the free parameters $P_{j'}$ since $x$ is nonconstant there. The single $X$ causes at most one extra collision per unit ball.

Between blocks require distance at least one on each such plane between new and previously placed projected frequencies in these families. The $Q$ directions escape by the integral ray choice (on $H$ by $r_1+r_2\ne0$ and on $S$ by their prescribed frequencies); $Y$'s escape by $z$ or the individual parking shifts. The $X$ column escapes on $S$ by its prescribed phase, and on every other plane by $P_*$. This proves all spacing requirements are compatible with the earlier choices. The raw Bessel estimates follow from §1.

Fill the remaining square slots with the direct ambient exponentials of §1. In reference coordinates, with data ordered as reserved $w$, direct square $h$, and target $u'$, the synthesis after (4) has the form
$$
 \begin{pmatrix}
 I+R_1&0&R_2\\
 D'&I&E\\
 B'&C'&I+E'
 \end{pmatrix}.
$$
Indeed, $\|R_j\|\le C_N\tau$ by the interaction estimate; $D',B'$ are bounded in terms of $N$; $C'$ is bounded independently of $N$ by transversality. The raw gains and Bessel bounds together with the target estimate in §5 give $E,E'=O(1/\log N)$. Choose $N$ first so $\|E'\|+\|C'\|\|E\|<1/2$. The lower-right two-by-two block is invertible by elimination, so the matrix with both $R$'s omitted is invertible with inverse norm bounded in terms of $N$. Choose $\tau$ sufficiently small. Invertibility of the full operator follows. Undoing the uniformly invertible input changes and the reference synthesis proves the theorem. The lower bound excludes any duplicated actual frequencies; affine phases differ from the usual linear phases only by unit constants.

## 7. Generic simplicial convex polyhedra

Fix a simplicial convex $3$-polytope with its labelled face list and choose any edge and its two incident faces $H,S$. The realization space contains an open neighbourhood of each realization in vertex coordinates: the strict supporting inequalities for all listed triangular faces persist, and these give the whole boundary (equivalently, every edge of this closed triangulation already has two incident faces). It suffices to check that each exceptional determinant condition is a proper polynomial condition.

Use the formal real vector space on the vertex labels. The difference plane of a face is the span of the differences of its three labels; distinct planes meet in a line exactly for faces sharing an edge. Assigning actual vertex coordinates is applying a linear map to $\mathbb R^3$. For three distinct faces to have generically independent normals, first suppose two share a line in formal difference space. The third cannot contain it, since an edge belongs to only two faces. Generically the first two planes map to distinct planes (their sum has dimension three), and their common line maps outside the third plane. If the three difference planes are pairwise disjoint except for zero, take as the three coordinate functionals generic forms each annihilating the corresponding plane. On each plane the other two forms are independently generic since restriction from the annihilator of a disjoint plane is onto its dual. Thus all three planes can map onto the three coordinate planes at once. These arguments prove that each required three-normal determinant is nonzero as a polynomial, also giving pairwise nonparallelism. Finally the formal vector $C+D-A-B$ has four labels in its support and cannot lie in the difference plane of any triangle. Its image is therefore generically transverse to each face plane. Removing finitely many proper polynomial zero sets proves the stated generic corollary.

This is a surface-measure statement, not an assertion about volume measure or all exceptional realizations. It uses no individual triangle-area exponential basis.

## Prior scope

[Iosevich–Lai–Liu–Wyman](https://arxiv.org/abs/1905.07032) proved Fourier-frame existence for surface measure on all polytope boundaries; the result here is a Riesz basis under the specified geometric conditions, removing redundancy rather than just establishing a frame. [Lai–Sheynis](https://arxiv.org/abs/2309.14625) treat structured exponential bases for multi-tiling measures, including a negative result for one lattice structure on the square boundary. The [tetrahedral construction](../../results/analysis-probability-and-optimization/s1085-polyhedral-boundary-riesz/PROOF.md) covers every tetrahedron and its products with boxes by a different block. The present generic three-dimensional result does not cover all geometrically exceptional configurations or faces of arbitrary polygonal shape. Targeted searches did not locate a prior basis theorem at this scope; priority remains provisional.
