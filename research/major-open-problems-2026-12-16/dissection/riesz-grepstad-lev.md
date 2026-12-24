# Hadwiger completeness and bounded remainder polytopes for one totally irrational rotation

Research draft, 16 December 2026. Proposed answer to [Grepstad–Lev, §§5.3, 5.6 and 7.1](https://arxiv.org/pdf/1404.0165#page=27) for the group \(\mathbb Z^d+\mathbb Z\alpha\). No claim about arbitrary translation subgroups. The proof has been independently checked; research priority remains provisional.

## 1. Statements

Let \(d\ge1\) and let \(1,\alpha_1,\ldots,\alpha_d\) be linearly independent over \(\mathbb Q\). Put \(\Gamma=\mathbb Z^d+\mathbb Z\alpha\). A polytope here is a finite union of full-dimensional closed simplices with disjoint interiors. Convexity and connectedness are not required; boundaries are ignored in equalities of indicators and in dissections.

For a bounded compactly supported function \(f\) on \(\mathbb R^d\), denote its periodization by
\[
 \chi_f(x)=\sum_{m\in\mathbb Z^d} f(x+m),\qquad x\in\mathbb T^d.
\]
For a set \(S\) write \(\chi_S=\chi_{\mathbf1_S}\); this is a multiplicity function, not necessarily zero or one. A bounded remainder set for \(\alpha\) satisfies
\[
 \left|\sum_{j=0}^{N-1}\chi_S(x+j\alpha)-N|S|\right|\le C
 \quad(N\ge1)
 \tag{1}
\]
on a common conull set of \(x\in\mathbb T^d\).

Use the affine flag invariants \(H_\Phi(\cdot,\Gamma)\) of [Grepstad–Lev, (5.1)–(5.2)](https://arxiv.org/pdf/1404.0165#page=26), including rank zero. Their precise convention is recalled below.

**Theorem A (bounded remainder polytopes).** A polytope \(S\) is a bounded remainder set for \(\alpha\) if and only if
\[
 H_\Phi(S,\Gamma)=0
 \quad \text{for every flag of rank }0,\ldots,d-1.
 \tag{2}
\]
Necessity is Grepstad–Lev, Theorem 5.1. They ask for sufficiency after Theorem 5.1 and note in §5.6 that the higher-dimensional case remained unresolved even for convex polytopes.

**Theorem B (equidecomposition).** Two polytopes \(A,B\) admit a finite dissection into corresponding polytopal pieces translated by elements of \(\Gamma\) if and only if they have equal volume and
\[
 H_\Phi(A,\Gamma)=H_\Phi(B,\Gamma)
 \quad \text{for every flag of rank }0,\ldots,d-1.
 \tag{3}
\]
This answers the one-rotation instance singled out in [Grepstad–Lev, §7.1](https://arxiv.org/pdf/1404.0165#page=36), not their question for general subgroups. It also gives the converse, with equal volumes, to their Theorem 7.2.

The common new implication we prove is the following. For any finite **real signed** combination \(f\) of polytope indicators with all these flag invariants zero, there is a bounded piecewise affine \(g\) on \(\mathbb T^d\) such that
\[
 \chi_f-\int_{\mathbb R^d} f=g-T_\alpha g,\qquad
 T_u g(x)=g(x-u)
 \tag{4}
\]
almost everywhere. We do not need or assert a converse for arbitrary real coefficients.

The method uses the gradient construction of [Grepstad–Lev, §§3.3–3.4](https://arxiv.org/pdf/1404.0165#page=13) for their parallelepipeds. The additional step here is to obtain the required finite surface-measure coboundary from the full family of flag invariants. The discrete-subgroup ingredient is closely related to the lattice case of [Lev–Liu, *Multi-tiling and equidecomposability of polytopes by lattice translates*](https://arxiv.org/abs/1804.09920). We give a direct induction that allows lower-rank discrete subgroups.

## 2. Flags and alignment in a hyperplane

Work in a Euclidean affine space \(V\) of dimension \(n\). By a polytopal step function we mean a finite signed real combination of bounded full-dimensional polytope indicators on \(V\), modulo null sets. In dimension zero use counting mass one on the point. Let \(\Delta\) be any additive subgroup of the direction space of \(V\).

An oriented rank-\(k\) flag is a nested chain of affine subspaces
\[
 V_k\subset V_{k+1}\subset\cdots\subset V_n=V,\qquad \dim V_j=j,
\]
with a chosen positive side of \(V_j\) in \(V_{j+1}\) at each step. Its local weight \(\omega_\Phi\) on a simplex indicator is the sum over matching face chains of the \(k\)-volume of the terminal face times all the adjoining-side signs (positive when the larger face lies on the chosen positive side). Equivalently, take successive jumps across \(V_{n-1}, V_{n-2},\ldots,V_k\) in that order, each time the trace from the positive side minus the trace from the negative side, and integrate the final step function on \(V_k\). For a simplex the first jump selects just the facet lying in the specified hyperplane with its sign or gives zero, up to lower-dimensional sets; iteration proves the formula. This construction extends linearly, ignores null modifications of the full-dimensional pieces, and cancels internal faces of subdivisions. It agrees with the usual additive convention on polytopes.

The invariant \(H_\Phi(f,\Delta)\) sums \(\omega_\Psi(f)\) over **distinct** flags \(\Psi\) obtained by translating \(\Phi\) by \(\Delta\); the side choices translate with the flag. Only finitely many can have nonzero weights. We also allow the trivial flag of rank \(n\) in auxiliary statements, whose value is \(\int_V f\).

Take one \(\Delta\)-orbit of affine hyperplanes that occur among the finitely many supporting planes of a simplex decomposition of \(f\), choose a representative \(W\) and a positive unit normal \(n_W\), and use that normal throughout the orbit. Let \(W_1,\ldots,W_s\) be the distinct supporting planes of the decomposition in that orbit and choose \(\gamma_i\in\Delta\) with \(W_i=W+\gamma_i\). On each \(W_i\) take the signed jump \(j_i\) of \(f\). With \(T_v\) also denoting translation of functions or measures on affine spaces, set
\[
 J_W=\sum_{i=1}^s T_{-\gamma_i}j_i\quad\text{on }W,\qquad
 \Delta_W=\Delta\cap\mathrm{dir}(W).
\]
For every flag \(\Psi\) in \(W\), including its trivial flag, extend it by appending \(V\) with the chosen side at \(W\). For that extended flag \(\widehat\Psi\) one has
\[
 H_\Psi(J_W,\Delta_W)=H_{\widehat\Psi}(f,\Delta).
 \tag{5}
\]
Indeed only translates with top proper plane some \(W_i\) contribute on the right. Those with that plane are obtained by translating by \(\gamma_i\) and then by \(\Delta_W\). Distinct lower flags count once on each side, even when their stabilizers are nontrivial. The first signed jump at \(W_i\) is exactly \(j_i\). For the trivial lower flag, (5) says \(\int_W J_W\) is the top proper invariant. This proves the alignment formula.

## 3. Discrete stabilizers and vanishing periodizations

**Lemma 1.** Suppose \(\Delta\) is discrete in the direction space of \(V\), with arbitrary rank from zero through \(n\). If a polytopal step function \(h\) has zero integral and all its proper flag invariants modulo \(\Delta\) vanish, then
\[
 \Pi_\Delta h=\sum_{\lambda\in\Delta}T_\lambda h=0
 \quad\text{a.e. on }V.
 \tag{6}
\]

**Proof.** In dimension zero this is the zero-integral assertion. Suppose the lemma holds below \(n\). Apply (5) to every hyperplane orbit for \(h\). Each aligned \(J_W\) has zero integral and all lower proper invariants zero for the discrete subgroup \(\Delta_W\). Thus \(\Pi_{\Delta_W}J_W=0\) a.e. on \(W\).

The distributional gradient of \(h\) is the finite sum of \(n_W j_i\,d\sigma_{W_i}\) over the supporting hyperplanes, where \(\sigma\) is relative Lebesgue measure. This is the facet jump formula by integration by parts on simplices. The periodization by \(\Delta\) is locally finite since all contributing functions and measures are compactly supported and \(\Delta\) is discrete. Group the gradient terms in the orbit of \(W\) by the translated hyperplane \(W+\lambda\), \(\lambda\in\Delta/\Delta_W\). On each such plane the resulting measure is the translate of
\[
 n_W\,(\Pi_{\Delta_W}J_W)\,d\sigma_W=0.
\]
This grouping is legitimate even if the normal projection of \(\Delta\) is dense: on a compact test support only finitely many original translated **face pieces** contribute. Hence \(\nabla\Pi_\Delta h=0\), so the periodization is constant almost everywhere. For full rank, integration over a fundamental domain gives \(\int h=0\), forcing constant zero. At lower rank the support is bounded after projection transverse to \(\mathrm{span}_\mathbb R\Delta\), so the periodization vanishes on a nonempty open region. This proves (6). \(\square\)

**Lemma 2.** For every proper linear subspace \(U\subsetneq\mathbb R^d\), the group \(\Gamma\cap U\) is discrete.

**Proof.** Write \(\pi(m,l)=m+l\alpha\) on \(\mathbb R^{d+1}\). Its kernel is the line through \((-\alpha,1)\), which is contained in no proper rational subspace by total irrationality. The map is injective on \(\mathbb Z^{d+1}\). Let \(M\) be the subgroup of \(\mathbb Z^{d+1}\) mapping into \(U\). Its real span \(E\) is rational, and is proper since \(\pi(E)\subset U\). Thus \(\pi|_E\) is an injective linear map, a homeomorphism onto its image. It sends the discrete group \(M\) to the discrete group \(\Gamma\cap U\). \(\square\)

## 4. Factoring the gradient by one translation

Assume all proper \(\Gamma\)-flag invariants of \(f\) vanish. There is no zero-integral hypothesis on \(f\). For each orbit \(W\) use (5) and Lemmas 1–2 to get
\[
 \Pi_{\Gamma_W}J_W=0.
 \tag{7}
\]
In particular the compactly supported surface measure \(J_W\,d\sigma_W\) is a **finite** sum of differences of compact polytopal surface measures by translations in \(\Gamma_W\). To see this, choose a half-open parallelepiped fundamental domain for \(\Gamma_W\) in its real span, extended by all transverse directions inside \(W\) and translated to an affine origin there. Denote this strip by \(C\). Only finitely many \(C+\lambda\) meet the bounded support. Put
\[
 \rho_\lambda=T_{-\lambda}\big((J_W\,d\sigma_W)|_{C+\lambda}\big).
\]
The sum of these measures on \(C\) vanishes by (7), and therefore
\[
 J_W\,d\sigma_W=\sum_\lambda(T_\lambda-I)\rho_\lambda .
 \tag{8}
\]
For the trivial subgroup, (7) itself just says \(J_W=0\). All restrictions here are still bounded polytopal step densities on the supporting plane up to null boundaries.

Undo the original alignment. Writing \(\eta_i=T_{-\gamma_i}(j_i\,d\sigma_{W_i})\), the actual jump-measure sum in this orbit is
\[
 \sum_i T_{\gamma_i}\eta_i=J_W\,d\sigma_W+\sum_i(T_{\gamma_i}-I)\eta_i.
\]
Multiplying by the constant unit normal and summing over the finitely many orbits gives
\[
 \nabla f=\sum_{\ell=1}^M (T_{\beta_\ell}-I)\mu_\ell,\qquad \beta_\ell\in\Gamma,
 \tag{9}
\]
where the \(\mu_\ell\) are finite vector measures carried by bounded hyperplane pieces, with bounded polytopal step densities. This is the main geometric implication of the flag hypotheses.

Pass to \(\mathbb T^d\) by integer periodization. For \(\beta_\ell=m_\ell+b_\ell\alpha\), \(b_\ell\in\mathbb Z\), translation there is just \(T_\alpha^{b_\ell}\). Every Laurent polynomial \(z^{b_\ell}-1\) is divisible by \(1-z\). Thus
\[
 \nabla\chi_f=(I-T_\alpha)G
 \tag{10}
\]
for a finite vector measure \(G\) given by finitely many translates of periodized bounded polytopal surface densities. On any bounded region of the periodic lift, only finitely many original hyperplane pieces occur. This finite factorization never sums over the dense group \(\Gamma\).

## 5. The potential is bounded

Let \(\bar G=G(\mathbb T^d)\) be the vector of total masses, using normalized Haar measure \(dx\). For \(k\in\mathbb Z^d\setminus\{0\}\), Fourier transformation of (10) gives
\[
 2\pi i k\,\widehat{\chi_f}(k)
  =(1-e^{-2\pi i k\cdot\alpha})\widehat G(k).
\]
The scalar on the right is nonzero, so \(\widehat G(k)\) is parallel to \(k\). Equivalently, all distributional curls vanish: applying \(I-T_\alpha\) kills them and their means vanish. There is a mean-zero real periodic distribution \(g\) with
\[
 \nabla g=G-\bar G\,dx.
\]
Indeed set \(\widehat g(0)=0\) and \(\widehat g(k)=k\cdot\widehat G(k)/(2\pi i |k|^2)\) otherwise. These are distributional Fourier coefficients since \(G\) is finite; no small-divisor estimate is needed.

For clarity, this distribution is an actual bounded function; no singular part on the walls can be hidden. Let \(g_\epsilon\) be its mollifications by a nonnegative smooth torus approximate identity. These have zero mean and \(\|\nabla g_\epsilon\|_1\le |G|(\mathbb T^d)+|\bar G|\). Poincaré's inequality gives a uniform \(L^1\) bound, so \(BV\) compactness on the torus gives an \(L^1\)-convergent subsequence. By distributional convergence the limit represents \(g\). Inside a fundamental cube cut by the finitely many supporting hyperplanes of the lifted measure, \(\nabla g=-\bar G\) away from those planes. Each open cell of this finite hyperplane arrangement is convex and on it \(g\) equals an affine function almost everywhere, by the zero-gradient criterion applied after subtracting the common linear part. There are finitely many bounded cells and the discarded walls are null. Hence \(g\in L^\infty\), with a piecewise affine representative.

Now (10) gives \(\nabla(\chi_f-(I-T_\alpha)g)=0\). The constant is its mean \(\int_{\mathbb R^d} f\), proving (4). Removing the union of all integral rotation translates of the exceptional null sets, telescoping gives simultaneously for all \(N\ge1\)
\[
 \sum_{j=0}^{N-1}\left(\chi_f(x+j\alpha)-\int f\right)
 =g(x+(N-1)\alpha)-g(x-\alpha),
\]
bounded by \(2\|g\|_\infty\). Taking \(f=\mathbf1_S\) proves Theorem A.

**Alternative uniform bound without \(BV\) compactness.** In the fixed coordinate directions, or any fixed basis of directions transverse to all the finitely many supporting-plane directions, one may bound line integrals of the mollified gradients uniformly. Indeed, choose a basis \(b_1,\ldots,b_d\) with \(n\cdot b_j\ne0\) for every occurring normal \(n\). Join any two points of the unit cube by at most \(d\) consecutive segments along these directions, of uniformly bounded lengths inside a common bounded region. Only finitely many pieces of the periodic lift meet a fixed enlargement of that region. For each such piece with density bounded by \(M\), bounding it by \(M\) times the entire hyperplane measure shows that the integral of its nonnegative mollification along \(x+t b_j\), over any segment, is at most \(M/|n\cdot b_j|\), by the change of variables from \(t\) and the plane to \(\mathbb R^d\). The constant term is harmless. This uniformly bounds the oscillations of \(g_\epsilon\), hence their sup norms by zero mean. A weak-* subsequential limit again represents \(g\).

## 6. Equidecomposability

For equal-volume polytopes \(A,B\) satisfying (3), apply (4) to \(f=\mathbf1_A-\mathbf1_B\). The integral is zero; the estimate just proved is exactly the bounded visiting-time difference (7.1) of [Grepstad–Lev, §7.3](https://arxiv.org/pdf/1404.0165#page=37). Their Theorem 7.1 and the explicit polytopal-pieces assertion immediately after it give the claimed dissection. Conversely, equal volumes and equal \(\Gamma\)-flag invariants follow by additivity and translation invariance.

Here is also a direct check of the final matching for polytopes. Since \(\chi_f\) is integral and has mean zero, (4) makes \(e^{2\pi i g}\) invariant under the ergodic rotation. It is therefore a.e. constant. Subtract a constant and then add a sufficiently large integer, obtaining a nonnegative bounded integer-valued transfer \(h\). The affine formulas for \(g\) imply \(h\) can be chosen constant on each open polyhedral cell. On a conull rotation-invariant set write \(a_j=\chi_A(x+j\alpha), b_j=\chi_B(x+j\alpha), h_j=h(x+j\alpha)\). Then \(a_j-b_j=h_j-h_{j-1}\). The zero-volume case is trivial; otherwise each of the sequences of nonzero \(a_j\)'s and \(b_j\)'s has uniformly bounded gaps since a nonempty open subset of its positive set is visited syndetically by the minimal torus rotation (use a finite subcover by forward translates).

At time \(j\), send the \(k\)-th of the \(a_j\) units to position \(h_{j-1}+k\) in the list of \(B\)-units starting at time \(j\) and moving forward. This is a bijection: choose integer cumulative counts \(B_j\) with \(B_j-B_{j-1}=b_j\), and set \(A_j=B_j+h_j\). The source labels \(A_{j-1}+1,\ldots,A_j\) and the target labels \(B_{j-1}+1,\ldots,B_j\) each partition \(\mathbb Z\); the rule matches identical labels since \(A_{j-1}=B_{j-1}+h_{j-1}\). All delays are uniformly bounded by the boundedness of \(a,h\) and the bounded gaps for \(b\). This rule is independent of the orbit origin. Label the finitely many integer lifts in \(A,B\) of points of the torus by fixed orders, using a unit fundamental cube. The bounded-delay match depends on finitely many translates of polytopal step functions and integer-lift tests. Cutting by their finitely many defining planes yields finitely many polyhedral pieces, translated by an integer multiple of \(\alpha\) plus an integer vector. The partitions cover up to null sets, or after taking closures in the usual disjoint-interior sense. This proves Theorem B independently of the matching result of §7.3. \(\square\)

## 7. Scope

The group \(\Gamma\) has **one** totally irrational generator over a lattice. Lemma 2 and the single Laurent factor in (10) are specific to this setting. A linear change of variables gives the same result for one totally irrational generator over any full-rank lattice. This neither proves completeness for all proper subgroups nor implies a classification of all convex exponential Riesz domains. In particular [Etkind–Grepstad–Kolountzakis–Lev, Theorems 5.1, 5.8 and Appendix A](https://arxiv.org/pdf/2511.21148#page=14) distinguish **one-dimensional output** cut-and-project sets from outputs of dimension at least two for a different implication, bounded-distance equivalence versus polytopal dissection of the windows. Those higher-output counterexamples do not concern (10) for one rotation. Their Theorem 3.1 instead answers the measurable equal-volume BRS question of Grepstad–Lev §7.2; their one-dimensional argument in §5 uses Grepstad–Lev's Theorem 7.1 to retain polytopal pieces. Neither statement supplies the direction from equal flag invariants used here.
