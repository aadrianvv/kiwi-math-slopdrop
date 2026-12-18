# The exact degree of polynomial permutation stability of finitely generated abelian groups

## 1. Result and prior

Let \(\Gamma=\mathbb Z^r\times T\) be finitely generated abelian, where \(T\) is finite. In the ordinary permutation-stability model, the repaired permutations must act on the **same** finite set. The optimal degree of polynomial stability, in the sense of Becker–Mosheiff's Definition 1.13 (an infimum over exponents), equals
\[
\boxed{\deg({\rm SR}_{\Gamma})=\max(1,r).}
\]
More precisely for \(r\ge2\), for every finite assignment to a fixed presentation with relation-defect sum \(\delta\), the sum of normalized Hamming edits needed is at most
\[
C_\Gamma\,\delta^{1/r}\log(2/\delta)
\tag{1}
\]
for \(0<\delta\le1\); for \(r=1\) the unified construction below gives \(C_\Gamma\delta\log^2(2/\delta)\), although the stronger linear rate in rank one is already known: \(\mathbb Z\times T\) is virtually free, so [Lazarovich–Levit, *Virtually free groups are stable in permutations*, Theorem 1.2 and Remark 7.1](https://arxiv.org/abs/2103.05583) apply. The rank-zero case is also known. The result gives the exact degree; we do **not** claim the log-free endpoint upper bound for \(r\ge2\).

[Becker–Mosheiff, *Abelian groups are polynomially stable*, IMRN 2021 (2018 preprint)](https://arxiv.org/abs/1811.00578), Theorems 1.16–1.17, give polynomial stability, an upper degree exponential in \(r\) for \(\mathbb Z^r\), and the lower degree \(r\); they explicitly pose closing this gap in §6. We import their local chart (Proposition 4.21), lattice-basis estimate (Proposition 4.3), the same-size lower bound, and their presentation invariance (Proposition 1.11). The new steps are a nearest-defect polynomial neighborhood bound, a variable-scale padded partition, and nested quotient cells that can be rounded to genuine finite actions. Exact-phrase and subject searches found no matching prior for the degree or this upper bound. No flexible-stability or arbitrary polynomial-growth group result is asserted.

Use the standard presentation in \(m\) coordinates, with ordinary unit generators \(e_i\) of \(\mathbb Z^m\), all pairwise commutations and period relations of lengths \(\beta_i\) in the last \(m-r\) directions. Thus
\[
 K=\left\langle \beta_i e_i:\ r<i\le m\right\rangle,\qquad \Gamma=\mathbb Z^m/K.
\]
Constants may depend on \(m\) and the periods. The trivial group and finite groups are covered by Becker–Mosheiff Proposition A.4, so from now on \(r\ge1\).

## 2. Distances to defects and local charts

Let \(X\) be the \(n\)-point permutation set, with the graph metric for moves by generators and inverses. Write \(D\) for the vertices where any pair of signed generator moves fail to commute, where any of the signed commutator word relations fail, or where one of the period relations fails. Then \(|D|\le C_m\delta n\): signed inverses preserve the pairwise Hamming commutation defect by left/right invariance and inversion, and replacing a two-word equality by its associated commutator only translates its failure set. Adding this fixed finite list of relations therefore costs only a fixed factor.

For \(a\ge0\) the metric \(a\)-neighborhood satisfies
\[
|N_a(D)|\le C_\Gamma |D|(1+a)^r.
\tag{2}
\]
For a vertex \(x\) at distance \(\ell\le a\) from \(D\), choose a shortest chronological word from \(x\) to some \(y\in D\). Sort it by generator index using adjacent swaps. Each swap uses signed commutation at a prefix of length at most \(\ell-2\), so its base is not in \(D\), even for the intermediate reordered words. Same-generator moves combine or cancel. For any resulting nonempty finite-period block, its first vertex lies at distance less than \(\ell\) from \(x\), hence the period fixes that vertex. The entire block can therefore be replaced by its minimum-absolute-value residue power (tie-broken once), without changing its endpoint; this never increases length. Thus \(x\) is the inverse image of \(y\) by a canonical sorted word with each free exponent in \([-a,a]\) and only \(\beta_i\) choices for each finite-period exponent. Every such word is a permutation, so counting reverse images proves (2), including \(x\in D\).

We use the following exact local chart: if the graph ball of radius \(30m^4 L\) about \(x\) contains no defect, its radius-\(L\) induced labeled ball is isomorphic to the radius-\(L\) ball about zero of some \(V_x=\mathbb Z^m/H_x\). This is [Becker–Mosheiff, Proposition 4.21](https://arxiv.org/pdf/1811.00578#page=33), because its sorted box of coordinate size \(30m^3L\) uses words of length at most \(30m^4 L\). If additionally \(2L+1\ge \max\beta_i\), their definition of \(H_x\) using stabilizer words of length at most \(2L+1\) shows \(K\subset H_x\). In every such quotient use the word metric for the same \(m\) unit directions. For \(t\) above a fixed constant, the ratio of its ball sizes \(|B(4t)|/|B(t/3)|\) is bounded by a constant depending on \(m\) alone. Indeed cover the integer cube \([-4t,4t]^m\) by \(O_m(1)\) translates of the \(\ell^1\)-ball of radius \(t/3\), using a lattice grid of mesh \(\lfloor t/(6m)\rfloor\), and project to the quotient.

## 3. Rounded dyadic cells in a genuine quotient

Here \(V=\mathbb Z^m/H\), with \(K\subseteq H\), is an arbitrary genuine chart quotient that need not be finite. Let \(b_1,\ldots,b_k\) be a Korkin–Zolotarev basis of \(H\), with \(L_i=\|b_i\|_2\). The lengths satisfy \(\|b_i\|\le C_m\lambda_i(H)\) by Becker–Mosheiff Proposition 4.3. Minkowski's second theorem in \(\operatorname{span}H\) gives \(\prod_i\lambda_i(H)\le C_m\det(H)\). Therefore the \(k\)-volume of the normalized vectors \(b_i/L_i\) is bounded below by \(c_m>0\) (empty volume 1). Complete these to a full matrix \(A\) by a choice of \(m-k\) standard coordinate columns: Cauchy–Binet gives some corresponding \(k\)-minor of magnitude at least \(c_m/\sqrt{\binom mk}\). The normalized full matrix has unit columns and determinant bounded below uniformly, so \(\|A^{-1}\|\) is bounded by a constant depending only on \(m\).

In the physical coordinates \(u=A^{-1}x\), the real quotient \(\mathbb R^m/H\) is the product of circles of circumferences \(L_i\), \(i\le k\), and \(m-k\) lines. The graph \(V\) is its integer-lattice image. Fix a bottom dyadic scale \(s_0\) sufficiently large in \(m,\Gamma\); take any hierarchy of dyadic scales \(s_0,2s_0,\dots,s_{\max}\). Independently for each coordinate choose a uniform shift on its whole circle, or over a length \(s_{\max}\) interval on its line. Use shifts shared among levels. At scale \(s\), a circle with \(L_i\le s\) is kept whole (a *short* direction); otherwise make \(2^{\lceil\log_2(L_i/s)\rceil}\) equal half-open intervals from the shifted origin. A line is cut into half-open intervals of length \(s\). All grids are nested; each constrained interval has length \(w_i\in(s/2,s]\), and a full short period has length at most \(s\). Every cell's lattice vertices have quotient word diameter \(\le\Delta_m s\), since their lifts can be chosen within one such product box, and the column vectors of \(A\) have unit norm. For example \(\Delta_m=m^{3/2}\) suffices.

There is a **repaired subcell** on each cell, carrying a genuine finite \(\Gamma\)-action. It includes every lattice class a fixed physical coordinate distance \(M_m\) or more from every constrained endpoint, and preserves all generator edges from a class a fixed larger distance \(M'_m\) from those endpoints. Here no boundary condition is used in a short direction. We verify this claim explicitly.

Choose a real center \(c\) of a lift of the cell, with arbitrary short coordinates. In each short direction take an integer side vector \(B_i'=b_i\); in each constrained direction round \((w_i-\lambda)A e_i\) componentwise to a nearest integer vector \(B_i'\). The constant \(\lambda>0\) will be fixed in terms of \(m\). The matrix of constrained coordinates of the constrained columns is \(Q={\rm diag}(w_i-\lambda)+E\), where the row sums of \(|E|\) are bounded by some \(J_m\) by the uniform bound for \(A^{-1}\). Choose \(\lambda>J_m+2\). With \(s_0\) large, \(w_i-\lambda>J_m\), so \(Q\), hence the full column matrix, is nonsingular. Let \(H'\) be the full-rank integer lattice generated by the \(B_i'\), and let
\[
P'=c+\sum_i[-1/2,1/2)B_i'.
\]
The short span \(H_{\rm sh}=\langle b_i:\ L_i\le s\rangle\) includes \(K\): for each standard period vector \(v=\beta_j e_j\in H\), its coordinate in position \(i\le k\) is an integer multiple of \(L_i\) bounded in modulus by \(C_m\|v\|\), so the multiple is zero if \(L_i>C_m\max\beta_j\). Choose \(s_0\) above this period bound. Thus \(\mathbb Z^m/H'\) is a finite \(\Gamma\)-set.

Every constrained coordinate of \(P'-c\) lies between \(\pm(w_i-\lambda+J_m)/2\), strictly inside the original cell. Conversely, given constrained coordinates \(q_i\) with \(|q_i|\le w_i/2-M_m\), solve \(Qb=q\). If \(\|b\|_\infty\ge1/2\), a row maximizing \(|b_i|\) gives
\[
|q_i|\ge (w_i-\lambda-J_m)\|b\|_\infty\ge w_i/2-(\lambda+J_m)/2,
\]
a contradiction for \(M_m>(\lambda+J_m)/2\). The short coordinates can be adjusted into \(P'\) modulo their exact periods, because after fixing \(b\) they run over a translate of one full short-period box. This proves the inset containment modulo \(H_{\rm sh}\).

Even though \(c\) is real, every coset of \(H'\) in \(\mathbb Z^m\) has **exactly one integer representative** in \(P'\): subtract the unique integer combinations of the side vectors that put the coordinates of \(x-c\) in \([-1/2,1/2)\). Project these integer representatives into \(V\). This is injective: two lifts inside the same constrained intervals cannot differ by a nonzero original period in a constrained circle direction (their difference there is strictly shorter than a full period) or by any period in a line direction. Any remaining difference is in \(H_{\rm sh}\subseteq H'\), contradicting uniqueness. For a lattice point at least \(M'_m>M_m+\max_j\|A^{-1}e_j\|_\infty\) from every constrained cut, adding any unit generator still lies in the inset core, so changing back to the unique \(P'\)-representative needs only short periods. Thus these edges agree in \(V\) with the finite quotient action. If no directions are constrained, the cell itself is an entire finite quotient with no rounding and all edges agree.

For a **fixed** lattice point and fixed scale, the unsafe-margin probability is at most \(C_m/s\), by the uniform phase in each constrained coordinate and the bound on interval widths. No independence across levels is claimed or needed.

## 4. Variable-scale clusters and their padding

Choose \(R\) large and a constant \(B_\Gamma>1000m^4\). For each vertex set
\[
r_x=\min(R,d_X(x,D)/B_\Gamma)
\]
(infinite distance capped at \(R\)). This function is \(1/B_\Gamma\)-Lipschitz on each graph component. Choose one independent uniform phase \(\xi\in[0,1)\), and partition positive radii into layers \(r_x\in[t,2t)\) for \(t=2^{j+\xi}\), \(j\in\mathbb Z\). Leave \(r_x=0\) and all layers with \(t<t_0\) to singleton actions, where \(t_0\) is a fixed large constant. For each other layer choose a deterministic maximal \(t\)-separated net in the **ambient** graph metric (distances between distinct net points \(>t\)). Order its centers deterministically. Choose a uniform radius \(\varrho\in[t,2t]\) by drawing the factor \(\varrho/t\) uniformly on \([1,2]\) independently of the layer phase. Within that layer assign every vertex to the first center whose closed radius-\(\varrho\) ball contains it. The net ensures coverage. Each cluster lies in \(B_X(z,2t)\) of its own center \(z\), and the initial defect distance of each center is at least \(B_\Gamma t\) or infinite. Choose its genuine quotient chart on radius \(L=\lceil10t\rceil\) from §2; take \(t_0\) large enough for all requirements including \(2L+1\ge\max\beta_i\).

For any fixed vertex \(x\) with \(r_x\ge2t_0\), and any fixed \(u>0\), its random cluster satisfies
\[
\Pr(B_X(x,u)\not\subseteq {\rm cluster}(x))
 \le C_\Gamma\min(1,u/r_x).
\tag{3}
\]
It suffices to prove this when \(u<r_x/8\). The possible radii of this entire ball lie between \(r_x-u/B_\Gamma\) and \(r_x+u/B_\Gamma\). The probability that a random layer boundary hits this interval is at most the interval length in \(\log_2\) coordinates, \(O_\Gamma(u/r_x)\). Condition now on the layer phase. There are \(O_m(1)\) possible competing centers in \(B_X(x,3t)\). To see this, use the radius-\(\lceil10t\rceil\) chart at \(x\); images of the centers have model radius at most \(3t\) and remain \(t\)-separated in the quotient, because a quotient path of length \(\le t\) between them would stay in the chart and transfer back. Their disjoint quotient balls of radius \(t/3\) lie in radius \(4t\), so the uniform volume-ratio bound in §2 applies. Each center's distance to \(x\) is within \(u\) of the uniform \(\varrho\) with probability at most \(2u/t\). If none is, each covering test on \(B_X(x,u)\) is constant, and if the layer agrees on the ball the first covering center is the same on it. This proves (3), including all vertices in the ball and not only the good net points. The grid phases of §3 are chosen only after these clusters, independently for each cluster.

## 5. Building the exact action and averaging its errors

Transport each cluster, using its center chart, to a finite subset \(C\) of its quotient. Choose top scale the largest fixed dyadic \(s_{\max}\le t/(10\Delta_m)\), and choose \(t_0\) so it is at least \(s_0\). Among the nested grid cells of §3, select the maximal ones (over the available levels) whose **full lattice vertex sets** lie in \(C\), omitting empty cells. They are disjoint. Replace each by its repaired finite action on the injected subcell; all remaining vertices of \(X\) become singleton actions. This is a genuine \(\Gamma\)-action on exactly \(X\): all selected images are disjoint and no lattice point is counted twice. Both a selected cell and any available parent through a cluster vertex lie within the center chart, since their model word diameters are \(\le\Delta_m s_{\max}\le t/10\) and the vertex lies at radius \(\le2t\). Paths for these diameter bounds transfer through the chart. Thus inclusion of each model cell in the cluster is a literal test on all its model lattice vertices, not on a truncated ball.

For fixed \(x\) with \(r_x\ge2t_0\), if there is no selected cell through \(x\), its bottom cell is not contained. Then its radius-\(\Delta_m s_0\) graph ball is not padded, which has probability \(O_\Gamma(1/r_x)\) by (3). If the selected cell is top-level, its unsafe-margin probability is at most \(C_m/s_{\max}=O_\Gamma(1/r_x)\) by conditioning on the cluster partition (top scales are comparable to \(r_x\) deterministically). For a selected scale \(s<s_{\max}\), the parent cell at scale \(2s\) is not contained. Hence the actual graph ball of radius \(2\Delta_m s\) about \(x\) is not padded. This is a necessary event measurable with respect to the cluster partition alone for fixed \(s\), even though selection of the cell depends on the grid. Conditional on that partition, being unsafe at scale \(s\) has probability at most \(C_m/s\). Consequently the probability of selecting this non-top scale and being unsafe is at most
\[
(C_m/s)\Pr(B_X(x,2\Delta_m s)\not\subseteq{\rm cluster}(x))=O_\Gamma(1/r_x)
\]
by (3). Summing over the \(O_\Gamma(\log(2+r_x))\) possible fixed dyadic scales, and using preservation of all outgoing generator edges at safe points, the probability of any changed outgoing edge at \(x\) is at most \(C_\Gamma\log(2+r_x)/r_x\).

The vertices with \(r_x<2t_0\) contribute \(O_\Gamma(\delta)\) in normalized expectation by (2), for \(R\ge2t_0\); vertices at the radius cap contribute at most \(C_\Gamma\log(2+R)/R\). In each dyadic block \(s\le r_x<2s\) below the cap, (2) bounds its proportion by \(C_\Gamma\delta s^r\). Therefore the expected fraction of changed vertices is bounded by
\[
C_\Gamma\left(\delta+\frac{\log(2+R)}{R}
   +\delta\sum_{\substack{s\le R\\ s\ {\rm dyadic}}}s^{r-1}\log(2+s)\right),
\]
where only \(s\ge1\) is needed. For \(r\ge2\) put \(R=\delta^{-1/r}\) to obtain (1) by a geometric sum. For \(r=1\), \(R=\delta^{-1}\) gives \(O_\Gamma(\delta\log^2(2/\delta))\). At bounded non-small \(\delta\) enlarge the constants; defect zero already gives an exact action. The sum of Hamming edit fractions is at most \(m\) times this changed-vertex fraction, and some realization attains the expectation bound.

Finally \(\log(2/\delta)\) does not affect the infimum defining degree: for every \(q>r\), the upper is \(O(\delta^{1/q})\). The lower degree \(r\) for the free abelian group is Becker–Mosheiff Theorem 1.17. It transfers to \(\mathbb Z^r\times T\) by assigning the torsion generators identity in their lower-bound examples, and then restricting any corrected action to the free generators. The rank-one and finite cases have degree 1 by the upper bounds and the definition. This proves the stated exact degree.