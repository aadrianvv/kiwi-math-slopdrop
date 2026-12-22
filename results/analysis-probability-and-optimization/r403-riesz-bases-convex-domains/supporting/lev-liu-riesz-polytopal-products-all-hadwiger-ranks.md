# All Hadwiger invariants vanish for exponential Riesz bases on polytopal products

Let \(A\subset\mathbf R^d\), \(d\ge2\), be a positive-volume polytope in the scissors-congruence sense (a finite union of full-dimensional simplices with disjoint interiors, not necessarily convex or connected). Let \(B\subset\mathbf R^m\) be bounded measurable with positive volume, allowing \(m=0\) with the single factor of measure one. If \(L^2(A\times B)\) has a Riesz basis of exponentials with arbitrary real frequencies, then **every proper-rank Hadwiger invariant of \(A\) vanishes**. Consequently \(A\) can be dissected into finitely many polytopes and translated piece by piece to form the cube of the same volume, in every dimension. This is a necessary condition, not a converse.

[Kolountzakis–Papadimitrakis (2002), Theorem 1](https://fourier.math.uoc.gr/~papadim/non-convex_non-spectral.pdf#page=1) prove the top rank for orthogonal exponential bases on nonconvex polytopes. [Lev–Liu (2021), Theorems 1.1–1.2](https://arxiv.org/pdf/1902.00876#page=2) prove all flag ranks and the scissors conclusion for orthogonal bases, and [Kolountzakis–Lev–Matolcsi (2023), Theorems 1.3 and 1.7](https://arxiv.org/pdf/2209.04540v3#page=4) imply their orthogonal product version. The present conclusion drops orthogonality entirely. It does not answer KLM's distinct orthogonal Problem 7.2 about recovering the other factor \(B\). [Shiwei Chen, December 18, 2026, Theorem 3](https://hexagonmath.org/2612.04016v1) already establishes all-rank necessity for pure polyhedral sets. This December 19 product manuscript therefore claims only the extension to arbitrary bounded measurable factors B as its distinct scope. The proof uses the [convex Riesz paper, Parts I–II](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/7cd969449ea50530b93ed2b1849978f172010ac2/research/riesz-convex-bodies) for the stationary setup, relative dimension and conditional matrix norm estimates. The new steps are a spanning-transversality ideal product and a cubical Clifford index comparison, which permit arbitrarily many boundary passages. The two-layer argument has a separate direct proof.

## 1. Stationary operator setup

Put \(\Omega=A\times B\) and use Borel representatives. We use a probability-preserving \(\mathbf R^{d+m}\)-action \(U_y\) on \(H_0=L^2(X,\mu)\), with joint spectral measure \(E\), and norm-continuous orthogonal projections
\[
 M_b=\int e^{2\pi i b\cdot y}B_y U_y\,dy,\qquad
 \|E(\Omega-b)-M_b\|\le\gamma<1\quad\text{for a.e. }b.
 \tag{1}
\]
Here \(B_y\) is a bounded multiplication operator on \(X\) and the integral has bounded support in \(y\). This is [Ortega-Cerdà, Proposition 5.2 and (5.6)](https://arxiv.org/pdf/2609.18426v2), using the direct-integral extension to bounded measurable sets in [the lattice-overlap paper, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/simple-spectrum/riesz-finite-perimeter-overlap.md#1-stationary-comparison-on-a-measurable-set). The latter version needs no assumption on the topological boundary of \(B\): the Fourier cutoff on the bounded measurable set is compared in norm to orthogonal projection onto disjoint translated bumps, the estimate survives strong passage to the hull, and Fourier transformation of the skew-coordinate direct integral gives the two fibers in (1). We use no ergodicity assumption. Indicator symbols converging off a common scalar \(E\)-null set give strongly convergent projections; a finite control measure is made by summing vector spectra of a dense sequence with positive summable weights.

Fix a flag \(\Phi=(V_k\subset V_{k+1}\subset\cdots\subset V_d)\) in \(\mathbf R^d\), with \(1\le k<d\), and put \(r=d-k\). Let \(n_j\) be the unit vector in \(V_{d-j+1}\) perpendicular to \(V_{d-j}\) on the positive side of that step of the flag, \(1\le j\le r\). They are orthonormal. Write \(G=\operatorname{span}(n_1,\ldots,n_r)\), \(L=G^\perp\) in the full ambient space, and take any \(p\in G\). In the direct integral in \(s\in L\), our joint cutoffs for a Borel set \(D\) have fibers \(E(D-p-s)\); write \(M\) for the comparison with fibers \(M_{p+s}\).

As in [Part II, §§1–3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/riesz-convex-bodies/FACETS.md#1-setup-and-trace-conventions), Fourier transforming in \(s\) identifies the direct-integral space with \(L^2(N,\tau)\) for \(N=L^\infty(X,\mu)\rtimes L\), with its canonical semifinite trace \(\tau\). Tangential left group unitaries are \(l_w\), \(w\in L\), and the action on \(N\) coming from \(G\) is \(\sigma\). Twisted translations are \(T_y=l_{y_L}\sigma_{y_G}\), with joint spectral variable \(s+\theta\) in the direct integral. Let \(\mathcal A\) be the commutant of right multiplication by \(N^G\), with dimension trace \(\operatorname{Tr}\). This trace and the trace \(\tau\) on \(N\) are different. As in Part II §2, a module isometry of \(qL^2(N^G)\) has range trace \(\tau(q)\); any infinite-trace projection contains finite orthogonal families of such copies with arbitrarily large sum of the \(\tau(q)\)'s. Their normalized vectors \(f_i\) satisfy \(E_G(f_i^*f_j)=\delta_{ij}q_i\). These constructions in §§1–3 of Part II apply with an arbitrary normal space \(G\). Here \(E_J\) denotes the trace-preserving conditional expectation onto \(N^J\) for subspaces \(J\subseteq G\), not the spectral measure \(E\).

For a normal frequency \(z\in G\), denote by \(e_z\) the indicator of the maximal support of a \(G\)-eigenfunction of frequency \(z\), with \(e_z=0\) if none, and set \(\nu(z)=\int e_z\,d\mu\). A maximal eigenphase is obtained by taking phases on the first nonzero member of a countable dense sequence in its eigenspace. The trace of the spectral projection for \(s+\theta\) onto \(z+D\) with \(D\subset L\) bounded measurable is \(|D|\nu(z)\) (Part II (4), whose proof does not depend on \(\dim G\)). The normal character module is the maximal phase times the fixed module; compressing its phase isometry by a tangential band of measure \(|D|\) evaluates the canonical trace on that band against \(e_z\). In particular an absolute sheet of normal coordinate \(g\) for the shifted variable \(p+s+\theta\) has weight \(\nu(g-p)\).

Let \(\mathcal D\subseteq\mathcal A\) be the norm-closed unital star algebra generated by \(M\), the joint affine half-space projections, and left multipliers from \(N\). All Boolean polyhedral cutoffs and hyperplane projections belong to it. The \(B\) cutoff is left multiplication by the spectral projection for the unitaries \(l_w\) with \(w\) in the \(B\) directions, all in \(L\), and belongs to it without any approximation of \(B\) by polytopes. All this uses the same translated-coordinate choice in (1).

## 2. A spanning-transversality compactness lemma

Call an operator \(\operatorname{Tr}\)-compact if it lies in the norm-closed ideal of \(\mathcal A\) generated by finite-\(\operatorname{Tr}\) projections. Equivalently every positive-threshold spectral projection of its absolute value has finite trace. We use the same terminology in finite matrix amplifications with the unnormalized matrix trace.

For \(J\subseteq G\) and a row \(F\) of elements of \(L^2(N,\tau)\), write
\[
 c_J(F)=\|E_J(F^*F)\|_2^{1/2}.
\]
The conditional Gram estimate of Part II §3 holds with \(J\) in place of its line: its positivity/Hölder proof, the half-space spectral splitting from \((T_y f)^*T_y g=\sigma_{y_G}(f^*g)\), and the smooth truncation/Cesàro approximation use only that \(E_J\) commutes with the normal action. Explicitly, \(c_J\) satisfies the triangle inequality and is lower semicontinuous in row \(L^2\); \(T_y\) preserves it, left multipliers from \(N\) cost their operator norm, and each half-space cutoff costs at most an absolute constant independent of row size. The integral formula gives the same boundedness for \(M\) by finite-sum approximation. Therefore each fixed polynomial in the generators of \(\mathcal D\) is bounded in \(c_J\), with constants independent of the number of row entries. No uniformity across a norm-approximating sequence of polynomials is required below.

Let \(R_\beta\) be projection onto a single character along a line \(\beta\subseteq G\). Then
\[
 c_J(R_\beta F)=c_{J+\beta}(R_\beta F)\ \le\ c_{J+\beta}(F).
 \tag{2}
\]
Indeed the row after projection has one common \(\beta\)-character, so its Gram matrix is \(\beta\)-invariant. The expectations satisfy \(E_J E_\beta=E_{J+\beta}\) by commutation, first in \(L^2\) and then on \(L^1\); this gives the equality. The inequality follows from the character-weighted Cesàro averages for \(R_\beta\), the triangle inequality and lower semicontinuity of the row norm.

Let \(Q\) be a bounded tangential band projection for \(l_w\), and let \(\beta_1,\ldots,\beta_t\) span \(G\). Then for single-character projections on those lines,
\[
 Z=QW_0 R_{\beta_1}W_1\cdots R_{\beta_t}W_t
 \quad\text{is }\operatorname{Tr}\text{-compact whenever }W_i\in\mathcal D.
 \tag{3}
\]
First take each \(W_i\) to be a polynomial. Applying (2) to the row from the leftmost projection backwards, and controlling each intervening polynomial at the then-current subspace \(J\), gives \(c_{\{0\}}(ZF)\le Cc_G(F)\). If a spectral subspace of \(|Z|\) above a fixed \(\epsilon>0\) had infinite trace, take row vectors \(F=(f_i)\) from the normalized orthogonal module copies in §1, with \(u=\sum_i\tau(q_i)\) arbitrarily large. Then \(c_G(F)^2=\sqrt u\). Put \(Y=ZF\). The matrix trace identity gives \(\|YY^*\|_2=\|Y^*Y\|_2=c_{\{0\}}(Y)^2\le C^2\sqrt u\). Since \(YY^*\) is supported on the left by \(Q\), with \(\tau(Q)<\infty\),
\[
 \epsilon^2u\le \tau(YY^*)\le \sqrt{\tau(Q)}\,C^2\sqrt u.
\]
This is impossible for arbitrarily large \(u\). Approximate each of the finitely many \(W_i\) in operator norm by polynomials and use that the compact ideal is closed. This proves (3) for arbitrary intervening elements of \(\mathcal D\).

## 3. Lexicographic boundary passages and ideals

Use a finite affine hyperplane arrangement \(\mathscr H\) subdividing \(A\) into cells whose open full-dimensional interiors have constant indicator. Form the limits of the cutoffs in (1) at
\[
 b=p+s+t_1n_1+\cdots+t_rn_r
\]
by sending \(t_1\) to zero with a prescribed sign first, then \(t_2\), and so on through \(t_r\). Write \(P_{\epsilon_1,\sigma}\) for the resulting projection, with \(\sigma=(\epsilon_2,\ldots,\epsilon_r)\). All exist and are within \(\gamma\) of \(M\). Indeed finite affine tests have the indicated successive pointwise limits and the \(B\) cutoff does not vary in these directions. Fubini applied first to \(t_1\) allows approaching from either sign through good parameters for almost every choice of the remaining variables. Bounded strong convergence of the projections and norm continuity of the comparison give the first estimate. Reapply Fubini and the same limit argument to each successive variable. Finally intersect the good \(s\)-sets for the finitely many signs. This works for **every** fixed \(p\), using good ambient parameters to approach the final affine slice, not an exceptional-set assertion on that slice.

For \(x=p+s+\theta\) lying on \(H'\in\mathscr H\) with normal \(a\in G\), define its *type* \(j\) to be the largest index for which \(a\cdot n_j\ne0\). The sign test at this hyperplane in any lexicographic limit depends only on \(\epsilon_j\): \(t_j n_j\) is its last nonzero term in the order of the iterated limits. At an \(x\) not on that hyperplane, the sign test is locally constant. Hyperplanes having normals outside \(G\) are null for the joint spectral projections at the final slice, by Fubini in \(s\in L\) for each fixed \(\theta\); we discard them there. Thus changing a single sign \(\epsilon_j\) affects the final symbols only on the union of the type-\(j\) hyperplanes. Every type-\(j\) hyperplane is a single character condition for a line \(\beta=\mathbf R a\subset G\), with its frequency shifted by \(p\). Choosing one normal from each type gives independent lines, since their last nonzero coordinate indices are distinct.

Write \(C_\sigma=P_{+,\sigma}P_{-,\sigma}\), \(A_\sigma=P_{+,\sigma}-C_\sigma\), \(D_\sigma=P_{-,\sigma}-C_\sigma\). Changes of the first sign give two exclusive projections supported on type-1 hyperplanes, all parallel to \(n_1^\perp\), and in a bounded tangential band \(Q\), since the cutoffs are supported in the closure of bounded \(\Omega\). Use \(H=Q\sum_h R_{\mathbf R n_1,h}\) as a common projection containing all these exclusive ranges, where the character sum ranges over the finitely many distinct shifted normal heights of type 1. If there are no such hyperplanes then the flag contribution is zero. In what follows \(\mathcal C=H\mathcal D H\) is a unital corner with unit \(H\), and \(\mathcal J\) is the intersection of \(\mathcal C\) with the trace-compact ideal. For \(j\ge2\), let \(I_j\subseteq\mathcal C\) be the closed linear span of
\[
 H W R_\beta W' H,\qquad W,W'\in\mathcal D,\quad
 R_\beta\text{ the single-character projection for some type-}j\text{ hyperplane}.
 \tag{4}
\]
It is a two-sided closed star ideal, since adjoining corner elements on either side simply changes \(W,W'\), and \(R_\beta\) is self-adjoint. The product \(I_2\cdots I_r\) is contained in \(\mathcal J\). For any product of generators (4), absorb all intervening corner elements into \(\mathcal D\)-factors, expand its leftmost \(H\) as the finite sum \(Q R_{\mathbf R n_1,h}\), and apply (3): the resulting word contains one line of each type \(1,\ldots,r\), spanning \(G\). Finite sums and norm closure give the assertion for all elements of the ideals. Consequently
\[
 \mathcal C/\mathcal J\ \longrightarrow\ 
      \prod_{j=2}^r\mathcal C/(I_j+\mathcal J)
 \quad\text{is injective}.                                                 \tag{5}
\]
In fact the image ideals \((I_j+\mathcal J)/\mathcal J\) have zero product. An element in all of them has \(x^*x\) in all of them and so do the positive \((r-1)\)th roots of \(x^*x\), by functional calculus vanishing at zero. Their product is \(x^*x=0\). Thus the intersection is zero. We use (5) for \(r\ge2\); the one-crossing case is described below.

For every sign vertex \(\sigma\), \(M\) identifies the two ranges \(P_{\pm,\sigma}\) isomorphically with \(\operatorname{Ran}M\) by the distance bound in (1); its restriction and its adjoint are bounded below. Quotienting both isomorphisms by the image of the common \(C_\sigma\) gives the isomorphism between the exclusive ranges. Concretely, as in Part I §3, the polar part of
\[
 S_\sigma=D_\sigma M\big(MP_{-,\sigma}M+1-M\big)^{-1}M A_\sigma
\]
is a partial isometry \(V_\sigma\) with \(V_\sigma^*V_\sigma=A_\sigma,\ V_\sigma V_\sigma^*=D_\sigma\), and both operators lie in \(\mathcal C\). The polar operation is continuous functional calculus on the positive spectral range, which is separated from zero by bounded invertibility between these ranges. There are finitely many sign vertices, so a common cutoff function may be used.

If \(\sigma,\sigma'\) differ only in coordinate \(j\), then the differences of \(A_\sigma,D_\sigma\) and \(V_\sigma\) belong to \(I_j\). For \(A,D\) this follows directly from support on type-\(j\) hyperplanes, by partitioning that finite union into disjoint pieces and using (4). For \(S_\sigma-S_{\sigma'}\) telescope the factors; the difference of the inverses is evaluated by the inverse-difference identity with middle factor \(M(P_{-,\sigma'}-P_{-,\sigma})M\). That factor is a sum of words containing the single-character projections on the type-\(j\) sheets, by the same partition of their union. Both ends are compressed by \(H\), so every term is in \(I_j\). Taking the polar formula with the common continuous cutoff respects the quotient by \(I_j\), giving the assertion for \(V\). In particular no claim of norm continuity of the moving sharp cutoffs is needed, and the corner cutoffs preserve exactly the stated sign-adjacency relation.

## 4. Clifford comparison of the alternating traces

For \(r\ge2\) work in matrices on the \(2^{r-1}\) sign vertices, graded by the parity of the number of negative signs. Write \(P_A=\operatorname{diag}(A_\sigma)\), \(P_D=\operatorname{diag}(D_\sigma)\), \(\mathbf V=\operatorname{diag}(V_\sigma)\). Let \(e_j\) send a sign vertex to the vertex with bit \(j\) flipped, with coefficient \((-1)^{\#\{\text{negative bits before }j\}}\), and identity \(H\) in the matrix entries. These are odd self-adjoint involutions and anticommute in distinct indices. Put \(C_*=\sum_{j=2}^r e_j\) and
\[
 F_A=P_A C_* P_A,\qquad F_D=P_D C_* P_D .
\]
These operators are odd self-adjoint on their respective compressed graded modules. In the quotient by \(I_j+\mathcal J\), the three matrices \(P_A,P_D,\mathbf V\) commute with \(e_j\) by the sign-adjacency result. There \(F_A\) is the sum of \(e_j P_A\) and a self-adjoint operator supported on \(P_A\) anticommuting with \(e_j\). Therefore \(F_A^2\ge P_A\) in that quotient. The corresponding statements for \(F_D\) and \(\mathbf V F_A\mathbf V^*\) have the **same** \(j\)-term \(e_j P_D\), while their other terms still anticommute with \(e_j\). Hence for every \(0\le t\le1\),
\[
 F(t)=(1-t)F_D+t\,\mathbf V F_A\mathbf V^*
 \quad\text{satisfies}\quad F(t)^2\ge P_D
 \ \text{modulo }I_j+\mathcal J
\]
for every \(j\). Injectivity of (5), which also holds in finite matrices, reflects positivity. Thus \(F_A^2\ge P_A\) and \(F(t)^2\ge P_D\) modulo the trace-compact ideal.

For an odd operator here take the index of its even-to-odd block, namely the trace of the kernel on the even part minus that of the adjoint kernel on the odd part. The displayed square bound makes the low spectral projections of the two squared blocks finite trace: in each stated support corner take a continuous function that equals one near zero and vanishes on \([1,\infty)\), so its operator belongs to the compact ideal. The index is locally constant along the norm-continuous path \(F(t)\). For completeness, at a fixed time cut the even-to-odd operator by paired domain and range spectral projections of its absolute value and adjoint absolute value at a small positive threshold. Both low projections have finite trace, and the two high spaces are identified by an invertible block by polar decomposition. Under a small norm perturbation this block stays invertible between the same high spaces. Bounded invertible row and column elimination reduces kernel and adjoint-kernel dimensions to those of the remaining block between the two low projections. Their difference equals the difference of the two finite projection traces by polar decomposition, hence is constant. These operations preserve dimensions because the induced maps between kernels are bounded invertible module maps. The index of \(\mathbf V F_A\mathbf V^*\) equals that of \(F_A\) by the even isometry between the support modules. Thus \(F_A,F_D\) have equal indices.

It remains to identify those indices as the alternating traces. Let \(Z_*\) be the spectral projection onto the intersection, over all \(r\) types, of the union of their hyperplanes, truncated to the tangential band \(Q\). Any intersection using one hyperplane of each type has independent normals and is a single affine \(L\)-sheet. There are only finitely many such intersections, so \(\operatorname{Tr}(Z_*)<\infty\) by the sheet trace formula. On the complement of \(Z_*\) within \(H\), some type \(j\ge2\) is absent at each spectral point. Partition that complement by the first absent type. The associated scalar spectral projections commute with the cutoffs and with the constant Clifford matrices. On each part \(A_\sigma\) and \(D_\sigma\) are independent of sign \(j\) *as indicators*, so the same square calculation gives actual invertibility of each odd block there. On \(Z_*\) the index is just even dimension minus odd dimension of the support projections, all of finite trace. Therefore
\[
 \operatorname{ind}F_A=\operatorname{Tr}\left(\sum_\sigma (-1)^{\#\mathrm{neg}(\sigma)} A_\sigma\right),
 \qquad
 \operatorname{ind}F_D=\operatorname{Tr}\left(\sum_\sigma (-1)^{\#\mathrm{neg}(\sigma)} D_\sigma\right).
\]
The alternating sums are supported on \(Z_*\) by sign cancellation on each part of its complement. The index equality proves vanishing of the trace of the full alternating cutoff
\[
 \Delta_\Phi=\sum_{\epsilon_1,\sigma}
        (-1)^{\#\mathrm{neg}(\epsilon_1,\sigma)} P_{\epsilon_1,\sigma}.
 \tag{6}
\]
For \(r=1\), the exclusive ranges are already on finitely many finite-trace normal sheets, and the single exchange gives their equal trace, hence (6) has trace zero also in that case.

## 5. The alternating symbol is the signed flag measure

We explain why the sheet integrals of (6) give the prescribed Hadwiger signs. First work on a single convex cell of the arrangement, with indicator chosen by its bounding inequalities. Fix a point on one of the \(L\)-sheets appearing above, ignoring intersections with hyperplanes whose normals are outside \(G\); these are null within the sheet. If the point lies outside the cell, all nearby lexicographic indicators vanish. If it lies in the cell, each active facet inequality imposes one requirement on the sign of its type. If a type is missing, the alternating sum cancels in that bit; if two active facets of the same type require conflicting signs, every entry vanishes. Otherwise there is exactly one admissible sign tuple and its product is the signed contribution.

In that nonzero case the active facets include one of each type. For each \(j\), take the face cut out by the active facets of types at most \(j\). The chosen normals of types \(1,\ldots,j\) span \(\operatorname{span}(n_1,\ldots,n_j)\), and all other active normals of those types lie in that space. The face is exactly of dimension \(d-j\) in the \(A\) coordinates: in its candidate affine space, a sufficiently small lexicographic motion using the admissible signs at indices \(>j\) makes every remaining active inequality strict, while all inactive inequalities stay strict. The motion can be made taking each earlier-index magnitude sufficiently small relative to larger ones, as in the actual iterated tests. Thus the faces form the unique nested chain with affine directions \(V_{d-1},\dots,V_k\), and the point belongs to the relative interior of the smallest face. The sign of index \(j\) says from which side of that face its containing face adjoins it in their successive affine spans. Conversely at a relative interior point of such a face chain, the facets containing its \(j\)th face have normals spanning \(\operatorname{span}(n_1,\ldots,n_j)\), so each type occurs. Every type-\(j\) facet through that point contains the \(j\)th face and restricts in the containing \((d-j+1)\)-face to the same inward side for \(n_j\); hence their requirements are consistent. The signed contribution is exactly the product of flag signs. These statements concern \(V_k\)-sheets in the \(A\) coordinates; \(B\) only contributes its independent indicator.

Now sum over a finite decomposition into convex cells with disjoint full-dimensional interiors. Lexicographic trajectories defining any individual indicator leave every active hyperplane that has a nonzero normal coordinate, and the other hyperplanes have already been discarded as sheet-null. Hence the indicator limits on the union are the sums of those on the separate interiors, and the signed alternating symbol is additive there. This is the usual additivity of flag measures, also seen here by cancellation on shared cuts. We have proved that its integral on each absolute sheet of normal position \(g\) is \(|B|a_g\), where \(a_g\) is the signed \(k\)-area of the face flags on that sheet and \(\sum_g a_g=H_\Phi(A)\) (see [Lev–Liu, §§2.4–2.5](https://arxiv.org/pdf/1902.00876#page=7)). There are only finitely many such \(g\).

## 6. Removing the spectral weights

The trace of (6) gives, for every \(p\in G\),
\[
 0=|B|\sum_g a_g\,\nu(g-p).
\]
Take \(p\) through the finitely many positions \(g'\), multiply each equation by \(a_{g'}\) and sum. Since \(|B|>0\), this gives
\[
 0=\sum_{g,g'}a_g a_{g'}\nu(g-g')
   =\int \sum_{g,g'}a_g a_{g'} e_{g-g'}(\omega)\,d\mu(\omega).
\]
For these finitely many positions the relation \(g\sim g'\) when \(e_{g-g'}(\omega)=1\) is an equivalence relation almost surely. Indeed \(e_0=1,\ e_{-z}=e_z,\ e_z e_w\le e_{z+w}\) by multiplying the partial phases on their common support. The integrand is therefore a sum over equivalence classes of squares of signed area totals. It vanishes almost surely, and summing the class totals gives \(H_\Phi(A)=0\). This does not require ergodicity. In an ergodic full translation hull each maximal support is invariant under the entire action, hence zero or one; the identities then balance the areas separately in every coset of the normal-subaction eigenfrequency group.

All positive proper ranks have now been handled. Rank zero vanishes identically; the cube has the same volume and all positive proper ranks zero. The [completeness of the Hadwiger invariants for translational equidecomposition](https://arxiv.org/pdf/1902.00876#page=5), due to Hadwiger–Glur, Hadwiger, Jessen–Thorup and Sah in the respective dimensions, yields the stated finite dissection and finishes the proof.
