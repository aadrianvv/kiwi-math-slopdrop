# Sharp lattice-point bound and exact successive minima for generalized permutohedra

Research proof draft, 17 December 2026. Independently checked. The lattice is the native type-\(A\) lattice (or its simultaneous linear image along with the polytope), not an arbitrary lattice unrelated to the root directions.

## 1. Statement and prior scope

Let \(V\) be a finite nonempty ground set, \(f:2^V\to\mathbb R\) a submodular function with \(f(\varnothing)=0\), and
\[
 B(f)=\{x\in\mathbb R^V:x(V)=f(V),\ x(S)\le f(S)\text{ for every }S\subseteq V\},
 \qquad x(S)=\sum_{v\in S}x_v .
\]
These are the real (bounded) generalized permutohedra in the submodular-base representation. No integrality, monotonicity, or symmetry of \(f\) is assumed. Put \(H=\{x:x(V)=0\}\), \(\Lambda=H\cap\mathbb Z^V\), \(D=(B(f)-B(f))/2\), and \(L=\operatorname{span}D\). The \(j\)-th successive minimum \(\lambda_j=\lambda_j(D,\Lambda\cap L)\) is the least \(t>0\) for which \(tD\) contains \(j\) linearly independent lattice vectors.

**Theorem.** For every translation \(a\in\mathbb R^V\),
\[
 \#((a+B(f))\cap\mathbb Z^V)\ \le\
 \prod_{j=1}^{\dim L}\left(\left\lfloor\frac2{\lambda_j}\right\rfloor+1\right).
 \tag{1}
\]
Moreover there is a single tree on \(V\) determining all the minima exactly. For its child-side fundamental cuts \(S_e\) set
\[
 c_e=\frac{f(S_e)+f(V\setminus S_e)-f(V)}2.
\]
The finite minima are \(1/c_e\) for the positive \(c_e\), with multiplicity, sorted increasingly. On \(L\) with dual lattice \((\Lambda\cap L)^*\), the polar of \(D\) has successive minima the positive \(c_e\), sorted increasingly: all the opposite-index primal–dual products are exactly \(1\). A single tree root basis and its dual realize both lists.

Thus (1) gives the exact rounded Betke–Henk–Wills bound for the standard lattice and all translates in this class, in arbitrary rank, even in the nonsymmetric extension. It includes weighted graphical zonotopes and arbitrary matroid base polytopes as special cases. For integer-valued \(f\) and \(a=0\), equality holds exactly when \(B(f)\) is a lattice translate of a sum of independent tree-root segments with positive integer lengths, allowing lower rank and including the empty sum.

**Prior.** Betke–Henk–Wills, [*Successive-minima-type inequalities* (1993), Conjecture 2.1](https://link.springer.com/content/pdf/10.1007/BF02189316.pdf#page=5) ask the rounded inequality for symmetric bodies and prove dimension two; see Fei Xue, [*The Discrete Monotonicity Property in Rank Two* (2026), (1.1)](https://arxiv.org/html/2610.39026v1#S1.E1) for its exact nonsymmetric Malikiosis form, Malikiosis's dimension at most three, and the quite different rank-two subgroup result in Xue's paper. Tointon [arXiv:2303.07384](https://arxiv.org/abs/2303.07384) gives general bounds but not the conjectured product. Wang–Xue [arXiv:2610.41125](https://arxiv.org/abs/2610.41125) address the different volume-times-product inequality, not (1). Bey–Henk–Henze–Linke [arXiv:1006.5574, Theorems 1.2–1.4](https://arxiv.org/pdf/1006.5574) study Ehrhart-coefficient bounds, including the parallelepiped case. Kiwi [R283](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r283-sharp-zonotope-ehrhart/PROOF.md) addresses sharp **coefficientwise**, hence unrounded, bounds for all lattice zonotopes and notes the rounding only when the relevant scales are integral. For integral graphical generators the scales here are integral, so that earlier theorem already implies this particular lattice-zonotope subcase, not arbitrary real weights/shifts or nonzonotopal generalized permutohedra. [R352](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/RANKING.md) concerns a simultaneous-translation proof obstacle, not (1). Targeted searches for the conjunction of generalized permutohedra/submodular bases, Gomory–Hu, successive minima, and Betke–Henk–Wills did not turn up the exact theorem or minima formula. The abstract cut-tree theorem below is classical and credited; the result is the geometry-of-numbers application.

## 2. Difference bodies and tree coordinates

For a permutation \(v_1,\ldots,v_N\), set \(S_i=\{v_1,\ldots,v_i\}\). The greedy vector \(x_{v_i}=f(S_i)-f(S_{i-1})\) belongs to \(B(f)\): summing over \(v_i\in A\), diminishing returns bounds each increment above by the corresponding increment along \(A\cap S_i\), so \(x(A)\le f(A)\). For any linear functional with coordinates in decreasing order along this permutation, summation by parts into partial sums shows the greedy vector maximizes that functional on \(B(f)\). In particular the upper bound \(x(S)\le f(S)\) is attained by placing \(S\) first. The same formula gives \(B(f+h)=B(f)+B(h)\) and \(B(tf)=tB(f)\) for \(t\ge0\), by equality of support functions. For \(\bar f(S)=f(V\setminus S)-f(V)\), which is submodular, the definition directly gives \(B(\bar f)=-B(f)\).

Thus
\[
 D=B(g),\qquad
 g(S)=\frac{f(S)+f(V\setminus S)-f(V)}2.
 \tag{2}
\]
Here \(g\) is symmetric submodular with \(g(V)=g(\varnothing)=0\), nonnegative by submodularity of \(f\). In particular \(D=\{x\in H:|x(S)|\le g(S)\ \forall S\}\).

The Gomory–Hu existence theorem for symmetric submodular functions gives a tree \(T\) on \(V\) such that, for each edge \(e=uv\), either component of \(T-e\) gives a minimum \(u,v\)-separating cut for \(g\); see [Williamson, *Network Flow Algorithms*, §3.4, p. 91](https://networkflowalgs.com/book.pdf#page=99), final paragraph after Algorithm 3.8. This is the cut-equivalent theorem, not just an all-pairs value matrix. Root \(T\) arbitrarily, let \(S_e\) be the child-side component, and set \(v_e=\mathbf e_{\rm child}-\mathbf e_{\rm parent}\), \(\phi_e(x)=x(S_e)\) on \(H\). Then \(\phi_e(v_{e'})=\delta_{ee'}\): no other tree edge crosses \(S_e\). Since these integral vectors and integral functionals are dual and their number is \(\dim H\), they form dual lattice bases. Equivalently \(x=\sum_e\phi_e(x)v_e\), and \(x\in\Lambda\) iff each \(\phi_e(x)\) is integral.

For each \(e\), all cuts on which \(v_e(S)\ne0\) separate its endpoints and take absolute value \(1\) on \(v_e\), hence \(c_e v_e\in D\) where \(c_e=g(S_e)\). Conversely \(|\phi_e|\le c_e\) on \(D\). In particular \(L=\operatorname{span}\{v_e:c_e>0\}\), with the indicated subbasis of \(\Lambda\cap L\).

## 3. Exact minima and lattice point count

For every \(t>0\), if \(tc_e<1\), each \(z\in tD\cap\Lambda\) has \(\phi_e(z)=0\), since the integer \(\phi_e(z)\) has modulus \(<1\). In the other direction \(v_e\in tD\) whenever \(tc_e\ge1\). Therefore the entire successive-minimum flag is
\[
 \operatorname{span}(tD\cap\Lambda)
   =\operatorname{span}\{v_e:tc_e\ge1\},
 \tag{3}
\]
including equality at thresholds. This proves the primal formula. In the polar on \(L^*\), the two same inclusions give \(\phi_e/c_e\in D^\circ\), \(|y(v_e)|\le1/c_e\) for \(c_e>0\); hence exactly the dual statement by swapping the roles of the bases.

For \(a+B(f)\) one has
\[
 a(S_e)+f(V)-f(V\setminus S_e)\le x(S_e)\le a(S_e)+f(S_e).
 \tag{4}
\]
All \(x\) there have the same \(x(V)\), so their \(|V|-1\) cut coordinates determine them, by applying the dual-basis identity to differences. If \(c_e=0\) there is at most one integer choice for that coordinate. Other intervals have length \(2c_e\) and hence at most \(\lfloor2c_e\rfloor+1\) integer choices, independent of their offset. Multiplying proves (1), even when the affine hull contains no integral vector or \(B(f)\) is a single point. If the affine hull does contain a lattice point then its integral points are an affine translate of \(\Lambda\cap L\), so this is precisely the same count in the natural intrinsic affine lattice.

Finally, for integral \(f\) and \(a=0\), \(x(V)=f(V)\) is integral and every integral choice of cut coordinates on that affine hyperplane yields an integral \(x\): subtract \(f(V)\mathbf e_{\text{root}}\), whose child-side coordinates are zero, and use the tree basis. Thus every vertex of the containing box (4) is integral. Equality in (1) forces all the corners of this box to lie in \(B(f)\), so convexity forces the whole box; in the tree basis it is an integral corner plus the independent segments \([0,2c_e v_e]\) with \(c_e>0\). Conversely for any such forest-root parallelotope (extend its forest to a tree), the tree is a lattice basis on its span, the successive minima are the reciprocal half-lengths by coordinate boxes, and the formula for the number of lattice points is exactly the product in (1).
