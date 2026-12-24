# The linear persistent torsion-rank kernel in dimension three

**Theorem.** In the independent tetrahedron-birth Linial–Meshulam process, write \(Y_n(u)=Y_3(n,u/n)\) and \(T_n(u)=\operatorname{Tor}H_2(Y_n(u);\mathbb Z)\). Fix \(c_3<a<b<\infty\). For \(a\le s\le u\le b\), let \(r_n(s,u)\) be the 2-rank of the image of the inclusion-induced map from \(T_n(s)\) to \(T_n(u)\) (the dimension of this image modulo twice itself). Set
\[
 t(u)=\min\{t:t=e^{-u(1-t)^3}\},\qquad w(u)=u(1-t(u))^2,\qquad
 H(x)=\tfrac12\left(\operatorname{atanh}g-g-g^3/3\right)
                    +\frac{x^6}{6(1-x)^3},\quad g=\frac{x}{1-x}.
\]
Then
\[
 \sup_{a\le s\le u\le b}
 \left|\,\frac{r_n(s,u)}{n}-H\big(w(s)t(u)\big)\right|
                      \xrightarrow{\mathbb P}0 .
\]
This theorem identifies persistent ranks of **actual induced integral torsion maps**, not just the two marginal dimensions. It is a fixed-compact law of large numbers: it does not assert a moving-endpoint limit, Gaussian fluctuations, an individual barcode, or an onset-window law.

We use the checked [original-leading approximation](linial-meshulam-original-leading-approximation.md), [linear rank and validation](linial-meshulam-linear-two-rank-limit.md), [seed series](linial-meshulam-explicit-two-rank-density.md), and [uniform rank curve](linial-meshulam-two-rank-full-curve.md). On the good event from those theorems \(T_n(u)\) is elementary abelian two throughout the compact. In particular persistent ranks agree there with ordinary ranks of maps of \(\mathbb F_2\)-vector spaces.

## 1. Fixed-time certification with a common anchor pool

First fix a finite set of deterministic times in the compact. A bounded leading original piece has an actual closed set of supporting triangular rows, \(f\) rows and \(f\) touched tetrahedra on \(f+1\) labels, and its restricted square signed row matrix \(D\) is an unbalanced cycle with pair trees. Its unique naked seed is the cycle part. Use the fixed private root triangle \(e_i\) of each labeled seed \(i\), choose orientations, and choose a signed chain \(y_{0,i}\) of its own tetrahedra with
\[
                      \partial y_{0,i}=2e_i+B_i .
\]
Indeed propagate unit signs around the restricted cycle, cancelling all rows but \(e_i\), and normalize its residual to \(2\). The odd public boundary \(B_i\bmod2\) has \(2f_i\) distinct triangular roots, all on the seed's own labels; the private seed roots are likewise intrinsic and unique. This is the deterministic seed classification. For any compatible attachment, \(D y_{0,i}=2e_i\) on its private coordinates.

A useful canonical-character observation is the following. On the elementary-two event take any integral representative \(x\) of a torsion element and a chain \(y\) with \(\partial y=2x\). For a closed attached piece, its row restriction reads \(D y_{\rm piece}=2x_S\); closure ensures no other columns there. The right mod-two kernel of \(D\) is the pure seed indicator (peel the pair trees). Hence \(y_{\rm piece}\bmod 2\) is that indicator times \(\sigma\in\{0,1\}\). Subtract \(\sigma y_{0,i}\), divide its coefficients by two, and obtain \(x_S-\sigma e_i\in\operatorname{im}D\). The piece's all-ones parity evaluation is therefore \(\sigma\), the parity of the coefficient of any fixed seed tetrahedron in \(y\). Consequently all closed attachments with this same naked seed give exactly the same character on actual torsion. This proves at most one dimension per seed without making an independence claim for different seeds.

Retain a fixed finite set of seed types once the original support cutoff is chosen, and for each present bounded seed at the upper sample \(b\), erase only its own prescribed faces. Compute private finite-wave and public finite-blocker flags on this auxiliary sample at all the finitely many times by marked bounded explorations at \(b\). As in the scalar proof, a bounded leading attachment forces private finite waves (erase its cycle from the pair graph); conversely any successful choice of finite private waves in mutually disjoint local balls gives a genuinely closed leading attachment. A public wave at one public root, disjoint from the other public roots and any of the bounded private attachments, gives an integral functional odd on \(B_i\) and vanishing on the seed-deleted sample. This blocks the actual torsion contribution, by the scalar integral lifting argument, independent of which attachment was chosen.

For the other direction of validation, use a **common deterministic pool** of \(2J\) distinct fresh vertices for all seeds, paired as \((\alpha_j,\omega_j)\). Here “fresh” means discard seeds containing any pool label, and discard explored private balls that discover such a label. For any fixed bounded type there are \(O(n)\) expected present labeled seeds. The old-label pool incidence costs \(O(1/n)\) of the expectation by symmetry. For a fixed capped exploration conditional on a prescribed seed, each discovered additional pool label has probability \(O(1/n)\), obtained by the fresh-label Bernoulli test; thus the expected number of discarded bounded sites for either reason is \(O(1)\). Rejecting oversized exploration caps separately costs an arbitrarily small fraction of \(n\) when the fixed cap is chosen large. The pool is fixed after \(J\) is chosen, not allocated greedily among the \(O(n)\) sites.

For each seed passing the private/public proxy at a fixed time, use the same scalar proof with the **naked** signed relation. For an anchor \(\alpha\) the chain
\[
                  W_\alpha=B_i+2\alpha*\partial e_i
\]
is an integral 2-cycle because \(\partial B_i=-2\partial e_i\). Cone it at its partner \(\omega\). Its potential top faces all avoid containing a private seed root: they are \(\omega\) plus an old public triangle, or \(\omega,\alpha\) plus two old vertices. In the seed-deleted sample, conditional on its predetermined mandatory tetrahedra being present in the original sample, the remaining Bernoulli law differs from the ordinary sample only in forcing finitely many faces absent. For the finite anchor trials, all non-core facet roots from different trials are distinct, and joint bounded-root exploration gives independent Poisson tree limits conditional on the public core flags. Hence when all the public roots are nonportable at the chosen large cutoff, taking \(J\) large gives arbitrarily high conditional probability at least one pair has all its further cone facets nonportable. Now make the portable cutoff large enough for the homogeneous fixed-candidate no-portable/outside-rational-shadow error to be small for the finite cone and time list; removing the seed faces changes this probability by \(O(1/n)\). This is precisely the scalar order of limits (first the fixed sites and times, then a fixed number of trials, then the cutoff). A passing pair has \(W_\alpha\) in the rational span of the auxiliary top boundaries. Therefore the local integral 2-cycle
\[
                       x_i=e_i-\alpha*\partial e_i
\]
represents actual torsion in \(Y_n\), since \(2x_i=\partial y_{0,i}-W_\alpha\). Its own piece evaluation is one, as the private balls avoid the reserved anchor pool. This verification uses a fixed-time Palm comparison on each prescribed seed, with no conditioning on success of an adaptively picked attachment. Markov's inequality against \(O(n)\) expected seeds bounds the total fraction of failing validations at the fixed times by an arbitrarily small error.

Across distinct bounded seeds, discard the \(O_{\mathbb P}(1)\) conflicting pairs of capped late seed/private neighborhoods that share at least two labels (not the appended cone-anchor trials), by the original-leading overlap count. The same discard is used at all the fixed test times: all the relevant private balls lie inside the capped upper neighborhoods. In particular for distinct non-discarded seeds \(i,j\), the triangular old root \(e_j\) cannot be a private row of seed \(i\) at any tested time. Every other row in \(x_j\) includes a reserved anchor, which all private balls avoid. Thus for **any** two tested times \(s\le u\), a validated source cycle \(x_j(s)\), viewed as the same integral cycle after inclusion, pairs with every validated target character \(q_i(u)\) as \({\bf1}_{i=j}\). If the target does not have site \(j\), it pairs zero with the entire selected target list. The equality for identical naked seed holds even if its bounded attachments or validation anchors differ over time; in particular this reasoning needs no inference about intermediate acceptance or a no-reappearance assumption.

## 2. Finite persistent ranks and the explicit kernel

Let \(I_v\) be the non-discarded, validated proxy sites at a fixed test time \(v\), and take their classes and characters as above. Their within-time pairing is the identity. For any error tolerance, the original-leading approximation ensures that for large fixed cutoffs and then large \(n\), the span of their actual characters has codimension at most \(\varepsilon n\) in \(T_n(v)^*\), simultaneously at the finite times, except with a probability that can be made arbitrarily small. To detail the errors: bounded original leading pieces supply the desired approximate span; each of their seeds forces that private proxy, and the public blocker kills a site's evaluation when appropriate. Bounded cap-overflow, label conflicts, local exploration and validation errors cost at most an arbitrarily small fraction of \(n\) seeds, with at most one lost dimension per seed by §1. The source span of the selected \(x_i(v)\) has the same codimension bound because of the within-time identity pairing. No exact spanning claim for unbounded pieces is needed.

For \(F:T_n(s)\to T_n(u)\), restrict its source to the span of these selected classes at \(s\) and evaluate its output against the selected target characters at \(u\). The matrix of this composite consists exactly of the diagonal copies of the shared labels \(I_s\cap I_u\), so its rank is \(|I_s\cap I_u|\). Restoring the omitted source space increases rank by at most \(\varepsilon n\), and retaining the full target rather than its tested characters adds at most the dimension of their common kernel, again \(\varepsilon n\). Thus the true persistent rank differs from the matching site count by at most \(2\varepsilon n\). These comparisons concern the actual maps between the nested complexes.

For the proxy count of one naked seed type with \(f\) required tetrahedra, acceptance at both \(s\le u\) means all its mandatory tetrahedra have arrived by \(s\), its \(f\) private roots remain finite-wave positive at \(u\), and its \(2f\) public roots are nonportable at \(s\). The finite marked root Palm limit gives independent tests on its distinct roots even if their old labels overlap within the seed, and independent mandatory clocks. The limiting mean number divided by \(n\), after the cutoffs grow, is therefore
\[
                     \frac{s^f t(u)^f(1-t(s))^{2f}}
                          {|\operatorname{Aut}\Sigma|}
                     =\frac{[w(s)t(u)]^f}{|\operatorname{Aut}\Sigma|}.
\]
For fixed types and caps this normalized count concentrates. Disjoint labeled seed tuples have asymptotically factored local marked tests. For overlapping pairs the joint presence exponent is at most one: every nonempty common tetrahedron subfamily with \(f_0\) faces uses at least \(f_0+1\) labels, by the strict seed incidence count; if no common face, overlap of at least one label also gives exponent at most one. Identical pairs have \(O(n)\) expectation as well. Hence the variance divided by \(n^2\) tends to zero. The caps can be removed in the fixed inner limits. Summing types exhausts the convergent seed series: \(w(s)t(u)\le w(s)t(s)<.11\) on the supercritical range, and the omitted size tail tends to zero. The site-error and rank comparison now prove joint convergence of \(r_n(s,u)/n\) at any finite list of fixed pairs, to \(H(w(s)t(u))\).

## 3. Uniformity on the fixed compact

Write \(F_n(s,u)\) for the actual torsion map on the good elementary-two event. By composition in this nested process, whenever
\[
 s_-\le s\le s_+\le u_-\le u\le u_+,
\]
its rank is bounded between \(\operatorname{rank}F_n(s_-,u_+)\) and \(\operatorname{rank}F_n(s_+,u_-)\). The outer pair factors through \(F_n(s,u)\); \(F_n(s,u)\) in turn factors through the inner pair. The lower bound needs only the outer bracketing, not the inner ordering.

Choose a finite deterministic grid of maximal gap \(\eta\) and bracket \(s,u\) by their adjacent grid values. If the inner order holds, the two grid ranks give both bounds by the preceding finite-pair convergence. If it fails, \(u-s\le2\eta\); the lower outer bracket remains valid and the upper bound is the smaller of the two marginal dimensions. The checked uniform rank curve controls those marginals at every time. The kernel \(H(w(s)t(u))\) is uniformly continuous on the compact ordered triangle, and its diagonal is the checked marginal \(H(w(v)t(v))\). Sending \(n\to\infty\) for the fixed grid and then \(\eta\downarrow0\) proves the stated uniform convergence.

For interpretation this is a finite-normalization integral-torsion analogue, not a consequence, of [Mészáros's persistent real Betti laws](https://arxiv.org/abs/2511.18338) for a different lower-face filtration. The fixed-degree normalized characteristic-independent Betti curves of [Xu v3](https://zenodo.org/records/25005834) have larger normalization and do not determine the rank of the actual torsion maps here.
