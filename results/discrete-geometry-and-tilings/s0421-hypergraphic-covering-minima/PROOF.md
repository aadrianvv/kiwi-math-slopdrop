# Exact covering minima of real hypergraphic polytopes

Research draft, 17 December 2026. A type-A lattice theorem for nonnegative Minkowski sums of coordinate simplices, with arbitrary real weights. It is not asserted for all generalized permutohedra or for unrelated lattices. The graphic covering-radius upper bound is prior, implicitly in Jafari's real interval lemma; the proof here is standalone and the result gives the entire sequence of covering minima, also for hyperedges.

Let V=[N], N≥2, let Δ_I=conv{e_j:j∈I} for each nonempty I⊆V, and put P=Σ_I w_I Δ_I with w_I≥0. Repeated hyperedges can be combined by summing weights. Translate P to H={x∈R^N: Σ_j x_j=0}, equipped with A=H∩Z^N. Assume P is full-dimensional in its original sum hyperplane; equivalently the positive-weight nonsingleton hyperedges connect V. For a partition 𝒫 of V write
\[
 c_w(\mathcal P)=\sum_{I:\ I\text{ meets at least two parts of }\mathcal P} w_I .
\]
Here a crossing hyperedge is counted once, no matter how many parts it meets.

**Theorem.** For each 1≤i≤N−1 the Kannan–Lovász covering minimum is
\[
 \boxed{\displaystyle
 \mu_i(P,A)=\max_{\mathcal P:\ 2\le|\mathcal P|\le i+1}
       \frac{|\mathcal P|-1}{c_w(\mathcal P)} .}
\tag{1}
\]
Thus the covering radius is the reciprocal of fractional hypergraphic strength, and the lower-dimensional extremal quotient can be realized by block sums, extended to rank i if necessary. A lattice-point-free translate satisfies the sharp width bound w_A(P)≤N−1 in this class. If all w_I are integers and P has an interior point of its native affine integer lattice, then μ_i≤i/(i+1), with simultaneous equality for the dilate NΔ_V.

## 1. Lattice-zonotope lemma

Let Γ be a full-rank lattice in a Euclidean k-space U and let v_1,…,v_m∈Γ span U. Vectors are indexed, so repeats, parallel pairs and opposites are allowed. A basis here means k linearly independent vectors, not a lattice basis. If b is a convex combination of their basis indicators, the zonotope
\[
 Z_b=\sum_{j=1}^m [-b_j/2,b_j/2]\,v_j
\]
covers U modulo Γ; the same holds if widths are enlarged coordinatewise.

For positive numbers t_j let M=Σ_j t_j v_jv_jᵀ, a positive definite operator on U. Given x, take a closest y∈Γ for the quadratic form M^{-1}. The comparisons with y±v_j give
\[
  |\langle M^{-1}(x-y),v_j\rangle|\le
      \tfrac12\langle M^{-1}v_j,v_j\rangle .
\]
The identity x−y=Σ_j t_j⟨M^{-1}(x−y),v_j⟩v_j proves covering at widths ℓ_j=t_j⟨M^{-1}v_j,v_j⟩.

These ℓ are dense in the basis-indicator polytope. In fact, with t_j=e^{s_j}, the vectors are gradients of
\[
 F(s)=\log\det M
     =\log\sum_{\text{bases }B}(\det V_B)^2 e^{s\cdot{\bf 1}_B}.
\]
For a relative-interior point b, minimize F(s)−b·s on the linear span L of differences of basis indicators. On the unit sphere of L the continuous function max_B s·(1_B−b) is strictly positive (if L=0 there is nothing to prove), so this function is coercive by the log-sum-exp bound. At its minimizer the gradient difference lies both in L and L^⊥, hence equals zero. Boundary points are relative-interior limits. The zonotopes then converge in Hausdorff distance; for a fixed x, possible witnesses y from a bounded containing region are finite in number, so covering persists. This proves the lemma without unimodularity. The closest-point estimate is a geometric reformulation of the same row/cycle leverage calculation in Jafari's graphical approximation lemma, rather than a claim of distinct priority for that input.

## 2. Integer copies and quotient covering

We show a broader upper-bound mechanism first. Let A_0 be any rank-k real quotient map on H for which Γ=A_0(A) is discrete (hence a full-rank lattice of U=im A_0). Put a_j=A_0(e_j−{\bf 1}/N); up to translation A_0 P is Σ w_I conv{a_j:j∈I}. Suppose weights b_I≥0 are rational and satisfy, for every real subspace W⊆U,
\[
 \sum_{I:\ \exists u,v\in I,\ a_u-a_v\notin W} b_I
       \ \ge\ k-\dim W .                                      \tag{2}
\]
Then the corresponding projected sum with weights b_I covers U modulo Γ.

Take an integer L with L b_I integral. Make L b_I distinct copies of each I; each copy may supply at most one nonzero vector a_u−a_v and may place that vector in any of the L summands of U^{\oplus L}. For any subfamily J of copies let W be the span in U of all possible differences from its copies (the zero subspace if none). The span of their admissible lifts is exactly W^{\oplus L}. Every copy contributing to the left of (2) for this W is outside J, so
\[
 \dim W^{\oplus L} + (\#\text{all copies})-|J|
     \ \ge\ L\dim W + L(k-\dim W)=Lk .
\]
The independent-partial-transversal theorem therefore selects Lk independent lifts from distinct copies: see [Rado 1942](https://doi.org/10.1093/qmath/os-13.1.83) and the defect version stated explicitly in [Welsh, *Transversal theory and matroids*, p.1324](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F01356CBECD75DDB09C199FBCF127380/S0008414X00042735a.pdf/div-class-title-transversal-theory-and-matroids-div.pdf#page=2). Equivalently append M−Lk independent dummy options shared by all M copy sets and use the ordinary full Rado theorem. Since each selected vector lies in just one summand, each of the L summands receives one k-element independent basis; label their union as a single indexed list of vectors in U. For each used copy replace its projected simplex by the segment between its two chosen vertices, scaled by 1/L. For each unused copy choose an arbitrary point in its projected simplex. The result is a translate of the zonotope with widths 1/L per selected vector. These widths are the average of the L basis indicators, so §1 proves covering and hence so does the original projected sum.

More generally the argument through (2) works with any finite sets of points from lattice translates in U, not just coordinate simplices; differences within each set must be in Γ. Rational input in this covering criterion is sufficient below. The case k=N−1 is the hypergraphic hypertree method: the partition condition for L integral copies becomes the Frank–Király–Kriesell packing theorem, but the partial-transversal argument above also works after arbitrary lattice projections where the chosen pairs need no longer be graphic.

## 3. Proof of the formula

Write R_i for the right side of (1). It is finite by connectivity. Take t>R_i. Because there are finitely many partitions, we can choose rational 0≤b_I≤t w_I with c_b(𝒫)≥|𝒫|−1 for every partition with 2≤|𝒫|≤i+1: start with all positive weights and approximate down sufficiently closely, keeping zero weights zero. For any quotient A_0 as in §2 of rank k≤i and any W⊆U of codimension j≥1, group vertices by equality of a_u+W. The a_u have affine hull U, so the resulting partition has at least j+1 blocks. Coarsen it to exactly j+1 blocks. Every hyperedge crossing the coarsened partition has a difference outside W, so its total weight provides the bound c_b(𝒫)≥j in (2). W=U is automatic. By §2 the projection of the weighted b_I polytope covers U, hence so does A_0(tP), because the latter contains a translate of the former. The translate comes from choosing any point in each remaining summand (tw_I−b_I)Δ_I.

This gives all rational quotient directions through rank i. To handle arbitrary directions, translate P so that 0 is interior, which does not change covering minima. For a real codimension-i direction E⊆H, the closure of its image in H/A is a connected closed subgroup of the torus, the image of a rational subspace F⊇E. Thus F has codimension at most i. For R_i<t_0<t, the rational-quotient result gives a point of every affine F meeting t_0P+A, hence a point interior to tP+A. The image of every parallel E translate is dense in its affine F translate on the torus by definition of F, so it also meets this open set. The case F=H is immediate from nonempty interior. All real directions work at scale t, proving μ_i≤R_i. This is the usual rational-projection reduction for covering minima; compare [Kannan–Lovász, *Covering minima*, 1988](https://www.cs.princeton.edu/techreports/1987/114.pdf).

For lower bound fix a partition 𝒫 with q≤i+1 blocks, q≥2. The block-sum map sends A onto the type-A lattice in q coordinates, since one integer representative coordinate per block suffices. A noncrossing hyperedge projects to a singleton; subtract all such points. The projection lies in c_w(𝒫)Δ_[q], since each crossing hyperedge maps to the simplex on the parts it meets. The standard simplex WΔ_[q] has covering radius (q−1)/W. Indeed, at scale s with sW<q−1 prescribe the q fractional residues all equal to (sW+1)/q∈(0,1). This coset exists in the total-sW affine hyperplane since the sum of residues is sW+1; subtract 1 from the last coordinate. No point of this coset is nonnegative with total sW, since it would have total at least sW+1. Conversely, for sW≥q−1, in any coset the sum of the q fractional parts is <q and differs integrally from sW, so it is ≤sW. Add nonnegative integers totalling their difference. Thus the rank-(q−1) quotient gives μ_{q−1}≥(q−1)/c_w(𝒫), and monotonicity gives the same lower bound for μ_i. Equivalently extend the block map by independent rational/integral coordinates to rank i: any cover upstairs projects to a cover of the block quotient. This also proves the claimed attainment by a suitable extremal quotient.

## 4. Scope, elementary consequences, and priority

The classical first covering minimum is the reciprocal lattice width; here R_1 gives width min_𝒫 c_w(𝒫) over two-block partitions. Any partition with at least two blocks has crossing weight at least this minimum by coarsening to two blocks, so μ_{N−1} w_A(P)≤N−1. If some translate has no lattice point then μ_{N−1}≥1 (indeed >1 for a closed body at a fixed translate witness), and width≤N−1. Dilates of Δ_V with width approaching N−1 from below have lattice-point-free translates by §3. If w_I are integers and an interior affine-lattice point exists, its image under any block map, after subtracting the noncrossing contribution, is an integral relative-interior point of the projected body, and hence all its q coordinates are positive. Indeed surjective projections send relative interior into relative interior, and a full-dimensional subset of the simplex cannot have a relative-interior point on a simplex facet. Thus c_w(𝒫)≥q for every partition, giving the non-hollow bound from (1). NΔ_V gives equality for every i and contains (1,…,1) in its interior.

For graph edges, Jafari's [*Tree packing and the graphic Additive Base Conjecture*, arXiv:2610.07034v1, Lemmas 4–7](https://arxiv.org/html/2610.07034v1#S2) already gives the weighted real box upper bound modulo the root lattice, with the same strength threshold. The currently titled [v4](https://arxiv.org/html/2610.07034v4#A1) presents a real approximation formulation and an extension to unequal edge bounds in Appendix B.1. Our proof of the box lemma is included to make the independent geometric argument and arbitrary projected-vector use explicit, not to count the graphic radius upper as new. The partition terminology and full-rank hypertree reduction are classical [Frank–Király–Kriesell, *On decomposing a hypergraph into k connected sub-hypergraphs*, 2003](https://egres.elte.hu/www/tr-01-02.html). A targeted search for weighted hypergraphic polytopes, exact lattice covering radius/minima and the covering quotient partition characterization found no same statement in these sources or in Codenotti–Santos–Schymura's [covering-minima discussion](https://link.springer.com/article/10.1007/s00454-021-00330-3). This is not priority certification. Generalized permutohedra may require negative coefficients in their signed simplex decomposition, and neither the inscribed-box argument nor (1) is claimed for that wider class.
