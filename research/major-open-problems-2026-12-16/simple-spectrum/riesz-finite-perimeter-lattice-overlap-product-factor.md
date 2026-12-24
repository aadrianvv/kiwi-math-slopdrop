# A lattice-controlled finite-perimeter factor of a Riesz product must itself multitile

Let \(A\subset\mathbf R^d\), \(d\ge1\), be bounded measurable of positive volume and finite perimeter. Let \(B\subset\mathbf R^m\) be any bounded measurable set of positive volume; \(m=0\) denotes the factor of volume one. Use the reduced boundary \(M=\partial^*A\), the outward measure-theoretic normal \(n\), and surface measure \(\sigma=\mathcal H^{d-1}|_M\). Put
\[
 \mathcal O(A)=\{z:\sigma(\{p\in M:p+z\in M,\ n(p+z)=-n(p)\})>0\}.
\]
Suppose \(\mathcal O(A)\) is contained in a full-rank lattice \(\mathcal L\subset\mathbf R^d\).

**Theorem.** If \(L^2(A\times B)\) has a Riesz basis of exponentials with arbitrary real frequencies, then \(A\) is a lattice multitile by \(\mathcal L\). Hence \(A\) has an exponential Riesz basis of its own. More precisely, for **every** ergodic invariant probability on the translation hull of the product spectrum, let \(\Gamma_G\) be its measurable eigenfrequencies for the \(G=\mathbf R^d\times\{0\}\) subaction (not its full eigenfrequency group). Then \(A\) multitiles by \(\Delta=\mathcal L\cap\Gamma_G\). If its \(\mathcal L\)-multiplicity is \(k\), then \([\mathcal L:\Delta]\) is finite and divides \(k\), and \(k\mathcal L\subseteq\Gamma_G\).

In particular, when \(B\) independently has an exponential Riesz basis, the product has one **if and only if** \(A\) multitiles by \(\mathcal L\), by the tensor product construction for the converse. No converse with arbitrary \(B\), and no conclusion about recovering a spectrum of \(B\), is asserted. For example, the theorem can rule out a given factor even when the other factor has neither an interior nor a null topological boundary.

The point-factor case is already proved in [the finite-perimeter lattice-overlap theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/simple-spectrum/riesz-finite-perimeter-overlap.md). It uses finite rank of an actual spectral projection and does not by itself apply to a product. For orthogonal bases, [Kolountzakis–Lev–Matolcsi (2023), Theorems 1.2 and 1.7](https://arxiv.org/pdf/2209.04540v3#page=4) imply that both factors weakly tile their complements, a different condition and an argument requiring orthogonality. [Wan (2026), Theorem 1.1](https://arxiv.org/pdf/2609.16674#page=2) gives Riesz nonexistence for products involving the listed particular factors (including unpaired convex facets, balls and shells). This is an exact factor theorem on the lattice-overlap class, not the general product conjecture. The new input is a trace formula that turns finite tangentially integrated dimension back into finitely many **actual normal eigenfrequencies**.

## 1. Stationary projections and the relative trace

Identify the physical product space with \(G\oplus L\), where \(G=\mathbf R^d\) and \(L=\mathbf R^m\). By [Ortega-Cerdà, Proposition 5.2 and (5.6)](https://arxiv.org/pdf/2609.18426v2), in the measurable-set form of [the point-factor paper, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/simple-spectrum/riesz-finite-perimeter-overlap.md#1-stationary-comparison-on-a-measurable-set), the following holds for every ergodic full translation invariant probability \(\mu\) on the compact hull \(X\) of the product spectrum. Its representation \(U_y f=f\circ\tau_y\) on \(\mathcal H=L^2(X,\mu)\), with spectral measure \(E\), has a norm-continuous family of orthogonal projections
\[
 M_b=\int e^{2\pi i b\cdot y} B_y U_y\,dy,\qquad
 \|E((A\times B)-b)-M_b\|\le\gamma<1
 \quad\text{for a.e. }b .
 \tag{1}
\]
The bounded multiplication coefficients \(B_y\) are supported in a fixed bounded set of \(y\). This measurable version comes from comparison of the Fourier projection with the projection onto disjoint bumps, passage to all hull configurations, and Fourier transformation of the skew-coordinate direct integral. It does not impose any boundary regularity on either factor.

For a fixed \(p\in G\), Fourier transform the direct integral in \(s\in L\) with the negative sign. We use [the crossed-product and right-module conventions of the convex Riesz paper, FACETS §§1–2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/riesz-convex-bodies/FACETS.md#1-setup-and-trace-conventions). Thus the direct integral is \(L^2(N,\tau)\), where \(N=L^\infty(X,\mu)\rtimes L\), whose elements in the trace Hilbert model have kernels \(a(x,\omega)\in L^2(L\times X)\). Left group translations act by \(l_w f(x,\omega)=f(x-w,\tau_w\omega)\). The normal action \(\sigma_g\) operates on \(\omega\) only. If \(\mathcal I_G\) is the invariant sigma algebra for \(G\) and \(C=L^\infty(X,\mathcal I_G,\mu)\), then \(D=N^G=C\rtimes L\): on the trace Hilbert model the invariant kernels are exactly those with \(G\)-invariant coefficients, and finite-trace tangential bands exhaust the identity. Ordinary left multipliers, the twisted translations \(T_y=l_{y_L}\sigma_{y_G}\), and their Borel spectral projections commute with right \(D\). The direct-integral comparison with fibers \(M_{p+s}\) belongs to this same commutant by the integral in (1). We write \(\operatorname{Tr}\) for its dimension trace, normalized so that a right-module isometry of \(qL^2(D,\tau)\) has range trace \(\tau(q)\). The two traces are not the same. In the direct integral before Fourier transformation the joint variable for \(T\) is \(s+\theta\), \(\theta\) being the spectral variable of \(U\).

Write \(R_F\) for the normal spectral projection of \(\sigma|_G\) over a Borel \(F\subset G\), or for its restriction to \(\mathcal H\) when explicitly in that space. Let \(Q_B\) be the left spectral projection \(1_B(l)\), corresponding to the \(B\)-cutoff in the variable \(s+\theta_L\). It commutes with every \(R_F\). Note that \(|B|=\tau(Q_B)\) does **not** make \(Q_B\) finite for \(\operatorname{Tr}\).

## 2. Finite relative trace forces a finite set of normal characters

For each Borel \(F\subset G\) let \(d_F(\xi)\in\{0,1,\ldots,\infty\}\) be the Hilbert-fibre dimension of \(R_F\mathcal H\) over the factor \((X,\mathcal I_G,\mu)\); \(\xi\) denotes a point of a standard measure-space realization of this factor and \(\bar\mu\) its measure. The factor and field can be realized using a countable generating family modulo null sets, because \(\mathcal H\) is separable. The projection commutes with \(C\), so its range is such a direct-integral field. We will prove
\[
           \operatorname{Tr}(Q_B R_F)=|B|\int d_F(\xi)\,d\bar\mu(\xi).
 \tag{2}
\]
Take measurable orthonormal sections \(v_i\) for \(R_F\mathcal H\), padded by zero on the invariant complement of \(e_i=1_{\{d_F\ge i\}}\). They can be obtained by conditional Gram–Schmidt from the projected members of a countable dense family, reindexing at each point. Thus \(v_i\in L^2(X)\), \(E_{\mathcal I_G}(\overline{v_i}v_j)=\delta_{ij}e_i\), and the sections span the fibres. Multiplication by \(v_i(\omega)\) on kernels defines a partial isometry \(J_i:L^2(D)\to L^2(N)\), with initial projection left multiplication by \(e_i\), orthogonal ranges, and \(\sum_i J_i J_i^*=R_F\) strongly. Indeed the conditional norm identity gives the isometry and the pointwise fibre decomposition applies on almost every \(x\)-section. These maps intertwine right \(D\): right \(b\in C\) multiplies the kernel by \(b(\tau_x\omega)\) and right group unitaries shift \(x\) only. It follows by normality and invariance of the trace under the module isometries that
\[
        \operatorname{Tr}(Q_B R_F)=\sum_i \tau(J_i^*Q_B J_i).
 \tag{3}
\]
For example, the summands come from the positive operators \(Q_B J_iJ_i^*Q_B\), whose sum is \(Q_BR_F\). This does not require the separate \(J_iJ_i^*\) to commute with \(Q_B\).

The module map \(Q_B J_i\) is left multiplication on \(L^2(D)\) by the \(L^2(N,\tau)\) kernel
\[
             a_i(x,\omega)=k_B(x)\,v_i(\tau_x\omega),
 \qquad
 k_B=\mathcal F^{-1}_{l}(1_B),\qquad \|k_B\|_{L^2(L)}^2=|B|.
\]
For bounded \(v_i\) this is the usual multiplication of the group-band left multiplier by a coefficient: \(Q_B v_i\) has exactly this kernel. For unbounded \(v_i\) first cut off \(v_i\) at modulus \(j\). The associated module maps are contractions since their conditional squared norms are bounded by \(e_i\); they converge strongly to \(J_i\) by conditional dominated convergence on \(L^2(D)\). The corresponding kernels converge in \(L^2(N)\) by invariance of \(\mu\). Testing on bounded right multiples in \(D\cap L^2(D)\) establishes the asserted left multiplication formula in the limit. The square of that module map, in the order \((Q_BJ_i)^*(Q_BJ_i)\), is left multiplication by the conditional expectation \(E_D(a_i^*a_i)\) on \(D\) (test its scalar products on those same right multiples). This is an \(L^1(D)\) coefficient and is bounded here since the map is a contraction. Therefore
\[
       \tau(J_i^*Q_BJ_i)=\|a_i\|_{2,\tau}^2
             = |B|\,\|v_i\|_2^2=|B|\int e_i\,d\bar\mu,
\]
giving (2). For \(m=0\), \(Q_B=I\) and \(k_B=1\) on the one-point group, with identical formulas.

Because the full \(G\oplus L\) action is ergodic, the \(L\)-action on \(\mathcal I_G\) is ergodic: an \(L\)-invariant set in that sigma algebra is invariant under both groups. The \(L\)-unitaries commute with \(R_F\) and carry the fibres of \(R_F\mathcal H\) unitarily along the factor action, so \(d_F\) is invariant and thus constant almost everywhere. This last assertion can be read directly from the conditional sections: composing them by \(\tau_w\) gives another spanning orthonormal field with supports \(e_i\circ\tau_w\); the dimensions agree. For each fixed \(F\), (2) divided by \(|B|\) is therefore a nonnegative integer or \(+\infty\).

If (2) is finite, define \(\zeta(S)=\operatorname{Tr}(Q_B R_S)/|B|\) for Borel \(S\subset F\). Orthogonal additivity and the normal trace make this a finite integer-valued Borel measure. Such a measure on Euclidean space is supported on finitely many points: the mass at each point of its support is at least one, by taking decreasing balls of positive integer mass. By (2) the null part \(R_{F\setminus\operatorname{supp}\zeta}\) is zero, not just its compression. Also, each nonzero \(R_{\{g\}}\) contributes exactly one to \(\zeta\). Indeed a maximal \(G\)-eigenphase at \(g\) spans that eigenspace over \(C\), and its support (the union of supports of all the eigenfunctions at \(g\)) is invariant under both \(G\) and \(L\), hence conull. This also follows from the point-character trace computation of FACETS (4). The nonzero characters form the countable group \(\Gamma_G\), since conjugates and products of maximal phases give inverses and sums, and distinct character spaces are mutually orthogonal in a separable Hilbert space.

Thus for finite relative trace the entire normal projection is a sum of finitely many genuine \(G\)-eigenprojections and the trace counts them times \(|B|\). Full ergodicity matters: for a nonergodic mixture of circle rotations with a continuously varying speed, a spectral band can have finite dimension on each base fibre and still contain continuous averaged spectral measure. It is the invariance and constancy of **all sub-band dimensions** that precludes this here.

## 3. Crossing the reduced boundary of \(A\)

Choose a finite control measure for \(E\) by a positive summable combination of vector spectral measures of a countable dense family, and let \(\rho\) be its marginal on \(G\), a control measure for the normal spectral projections. The finite-perimeter structure facts used here are those in [the point-factor proof, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/simple-spectrum/riesz-finite-perimeter-overlap.md#2-half-space-blowups-and-a-finite-jump-on-just-one-side). Off an \(\mathcal H^{d-1}\)-null exceptional set, each point is of density zero, of density one, or in the reduced boundary with tangent half-space blowup in local \(L^1\). For any fixed \(z\), at \(\sigma\)-almost every \(p\in M\) with \(p+z\in M\) the two normal lines agree (countable \(C^1\) parametrizations and the nullity of transverse intersections). Tonelli in \(\sigma(dp)\rho(dz)\), also applied to the definition of \(\mathcal O(A)\), gives for \(\sigma\)-almost every \(p\in M\):
* The preceding three alternatives apply at \(p+z\) for \(\rho\)-almost every \(z\).
* At a reduced boundary hit the normals are \(n(p)\) or \(-n(p)\), and the second case, modulo \(\rho\)-null sets, requires \(z\in\mathcal L\).

Write \(F^1_p\) for the normal coordinates \(z\) with \(p+z\) a density-one point, and \(F_p^\pm\) for the boundary hits with \(n(p+z)=\pm n(p)\). These are Borel with the usual measurable reduced-boundary representatives. Fix such a \(p\). Define orthogonal projections in the right-module commutant
\[
                  C_p=Q_B R_{F_p^1},
       \qquad A_p^\pm=Q_B R_{F_p^\pm},\qquad P_p^\pm=C_p+A_p^\pm.
\]
We have
\[
                  \|P_p^\pm-M\|\le\gamma,
              \qquad (M)_s=M_{p+s}.
 \tag{4}
\]
To see this, fix an \(s\) for which (1) holds for almost every parameter in its parallel normal slice; this is true for almost every \(s\) by Fubini, independent of \(p\). Approach \(p\) by \(p+t v\) with \(v\) in the ball of radius \(1/4\) about \(\mp n(p)\). The average in \(v\) of the \(L^1(\rho)\) error of the normal indicator of \(A\) compared to \(1_{F_p^1\cup F_p^\pm}\) tends to zero by the density/half-space limits and dominated convergence. For any sequence \(t\downarrow0\) choose \(v\) along the conull good set in this slice with that error tending to zero. The same choice works for the product indicator, since the tangential indicator \(1_{B-s}(\theta_L)\) is fixed and only decreases the error in the original spectral control measure. Boundedness and absolute continuity then give strong convergence on every vector. Norm continuity of \(M_{p+t v+s}\) proves (4) fibre by fibre. The limiting projections are already specified by Borel spectral symbols, so no measurable selection of the approaching parameters is necessary.

The operator \(M\) maps the ranges of \(P_p^+\) and \(P_p^-\) isomorphically to its range, by the two projection distance bounds. Quotient these isomorphisms by the common closed image of the range of \(C_p\); in the orthogonal complements the resulting isomorphism maps \(\operatorname{Ran}A_p^+\) to \(\operatorname{Ran}A_p^-\) and is right \(D\)-linear. For example, its formula is the compression of
\(P_p^- M(MP_p^- M+1-M)^{-1}MP_p^+\);
the inverse is bounded by the gap. Taking the polar isometry shows
\[
                        \operatorname{Tr}(A_p^+)
                  =\operatorname{Tr}(A_p^-)<\infty .
\]
Finiteness on the minus side holds because \(M-p\) is bounded and \(\rho\)-almost every such point lies in the lattice \(\mathcal L\). The finite-trace conclusion of §2 now applies on the **plus side too**. Consequently at \(\sigma\)-almost every \(p\in M\), its normal eigenfrequency hits in \(M\) have normal \(\pm n(p)\), occur in finite equally numerous sets, and all its opposite hits are already in \(\Delta=\mathcal L\cap\Gamma_G\). This conclusion includes the zero-frequency same-normal hit at \(p\). No point atom can lie in any discarded \(\rho\)-null Borel set.

## 4. The factor really multitiles

Discard from \(M\) the exceptional set in §3 and all its translates by the countably many elements of \(\Gamma_G\) intersected with \(M\); the removed portion is still \(\sigma\)-null. At a remaining \(p\), if \(q=p+z\in M\) with \(z\in\Gamma_G\) has the same normal, take an opposite hit \(r=p+w\) with \(w\in\Delta\), which exists by the equal count and the zero hit. The boundary point \(q\) is also good. Its opposite hit \(r\) has offset \(w-z\in\Gamma_G\), hence \(w-z\in\mathcal L\), forcing \(z\in\Delta\). Thus every surviving same-normal hit lies in \(\Delta\) as well. The oriented normals in the \(\Delta\)-class of \(\sigma\)-almost every \(p\in M\) sum to zero.

Because \(\Delta\) is a lattice subgroup, the sum of translates of \(1_A\) by \(\Delta\) is locally finite. Its distributional gradient is the sum of the translates of \(-n\sigma\). In any bounded observation region this is a finite sum of measures, and at surface-almost every point of the union of translated boundaries its density is the sum of the oriented normals at the corresponding \(\Delta\)-class of points. By the preceding cancellation the gradient is zero. Thus the periodization is a constant almost everywhere, a positive integer \(k_\Delta\) because it is an integer-valued function and \(A\) has positive volume. Boundedness of \(A\) makes that impossible if the real span of \(\Delta\) is proper: far from that span in an orthogonal direction the sum vanishes. Hence \(\Delta\) is full-rank. Splitting \(\mathcal L\) into \(\Delta\)-cosets gives \(k=[\mathcal L:\Delta]k_\Delta\), and the elementary index argument gives \(k\mathcal L\subseteq\Delta\).

A bounded measurable lattice multitile admits an exponential Riesz basis by [Kolountzakis, Theorem 1](https://arxiv.org/pdf/1305.2632#page=3). If \(B\) has one, taking the Cartesian product of the two spectra gives the tensor-product Riesz basis on \(A\times B\). This proves all claims. \(\square\)
