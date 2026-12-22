# Referee report on `riesz/PROOF.md`

*AI-generated referee report, 22 December 2026. It is not a substitute for human peer review.*

Object: [PROOF.md](../riesz/PROOF.md), [STATUS.md](../riesz/STATUS.md), [check_rank.py](../riesz/check_rank.py).

Claim: if $K\subset\mathbb R^d$ is a centrally symmetric convex polytope with centrally symmetric facets, and the facet vectors $v_F$ generate a group of rank at most $d+1$, then $L^2(K)$ has a Riesz basis of exponentials.

## Verdict: CORRECT

I rederived every step and found no mathematical gap. The author's own verdict, PARTIAL (the classification for $d\ge4$ stays open), is the right one.

Three small additions are recommended (§3 below). None of them repairs an error. The gain over the published literature is real but modest (§5).

**What depends on Chen–Zheng (arXiv:2612.33279, not refereed):** only the "only if" half of the Corollary, and in STATUS.md the necessity row, the statement that $d=2,3$ are completely classified, and the "if and only if" sentence. The quoted statement matches their Theorem 1.1. The Theorem, Theorem 1, Lemmas 1–4 and the "if" half do not use it.

## 1. Step-by-step check

**Pairing (0) and the role of facet symmetry: correct.** The outward normals give $-\nabla\mathbf 1_K=\sum_F u_F\sigma_F$. With $F=2c_F-F$ the opposite facet is $-F=F-2c_F$, so opposite facets pair off with $v_F=2c_F$. This is the only use of central symmetry of facets. Without it $-F$ is not a translate of $F$ and (0) fails.

**Lemma 1: correct.** $\Gamma$ spans $\mathbb R^d$ by testing (0) on linear functions. For rank $d+1$, the identity component $V$ of $\overline\Gamma$ has $v\ge1$, $\Gamma\cap V$ is dense in $V$ and has rank $v+1$, and Kronecker gives independence of $1,\alpha'_1,\dots,\alpha'_v$. The transformation rule for (0) is right.

**Lemma 2: correct, and the bound is uniform.** I rederived the coarea factor ($1-|u''|^2=|u'|^2$), the slice formula, the signs of $Q_k$ for $k<0$, the vanishing of the curl, and the integration.
* *Rational fibres.* There are none. After Lemma 1 the rotation acts as $(y,s)\mapsto(y+\alpha',s)$: the same minimal, uniquely ergodic rotation of $\mathbb T^v$ on every fibre. Non-ergodicity on $\mathbb T^d$ comes only from the coordinate $s$, which is fixed. No orbit closure drops dimension.
* *Uniformity in $s$.* The bound uses only the number of folded sheets, the finite list of $k_i$, and the $(v-1)$-measure of slices of bounded polytopes. All are bounded independently of $s$.
* *The one thing that could go wrong* is a fibre mean $c(s)=\int n(y,s)\,dy$ that depends on $s$; then (1) would fail. The proof excludes it correctly: for $m=(0,m'')$ one has $m\cdot v_i\in\mathbb Z$, because $\alpha''=0$.

**Lemma 3, step 1: correct.** The enumeration, the formula for $\delta_n$, the cluster sum $\Psi(z+j\alpha)-N_jG(z)$ and the limit $c_z$ are right. $\Psi$ is, on each fibre, a sum of a uniformly bounded number of terms (affine function) × (indicator of a convex set), so uniform equidistribution over convex sets suffices.

**Avdonin's theorem: hypotheses met.** Grepstad–Lev's Theorem 7.1 asks for separation, bounded $\delta_j$, and averages over $N$ consecutive indices within $1/(4|I|)$ of one constant $c$. The mean-value condition is thus "close to a common constant", not "mean zero". The proof uses exactly this, and the passage from aligned blocks to all blocks is correct. Alemany–Nitzan (arXiv:2501.11598, introduction and Theorem 4.2) state the theorem with aligned blocks directly.

**Lemma 3, step 2 (gluing): correct.** Checked: windows start in $P\mathbb Z$, so aligned blocks are not cut; the junction repair moves points by at most $\rho$ and keeps separation $\min(\rho/4,\sigma_0/2)$ and block means at most $3/16$; the separation constant $\sigma_1$ is fixed before the $A_i$ are chosen; the transplanted test vectors keep their norms; the tail estimate is the standard Plancherel–Pólya bound. The contradiction is valid for both alternatives.

**This step also has an independent published proof.** Alemany–Nitzan, Theorem 4.2, give an explicit lower Riesz bound in Avdonin's theorem depending only on $\sup|\delta_n|$, the block length, the separation and the block-mean bound. Uniformity over the family $\mathcal F$ follows at once. The passage most likely to hide an error is therefore confirmed by a second route.

**Lemma 4: correct.** The Fourier coefficient identity, the fact that $\mathcal U,\mathcal V$ are unitary, and the commutation with $L^\infty(\mathbb T)$ are right. Uniform bounds come from Lemma 3. Measurability holds: $D$ is given by an explicit formula, with $J_z$ measurable in $z$, so $z\mapsto D_z$ is a measurable field; the inverse of a measurable field of uniformly invertible operators is measurable. On the other side, an operator commuting with the diagonal algebra is decomposable, and so is its inverse, so no family of bases has to be chosen measurably. The identification of the fibre with $\mathcal A_\omega$ for a.e. $\omega$ is properly justified. General position of the lattice, which Grepstad–Lev assume, is not needed here.

**Discrepancy citation: applies.** Kuipers–Niederreiter, Ch. 2, §1, Theorem 1.6 is the comparison of isotropic and ordinary discrepancy. I could not open the book. arXiv:2502.06202 cites exactly this theorem for $D_N^*\le J_N\le C_d(D_N^*)^{1/d}$, which is what is needed. It can also be proved in three lines:
cut $[0,1)^v$ into $M^v$ cubes. A convex set $C$ has at most $c_vM^{v-1}$ cubes meeting its boundary. Counting cubes inside $C$ and cubes meeting $C$ gives an error at most $M^vD_N+c_v/M$. Let $N\to\infty$, then $M\to\infty$. The box discrepancy $D_N$ of a rotation orbit is uniform in the starting point up to a factor $2^v$, since a translated box is a union of at most $2^v$ boxes.

**§5 (products, segment summands): correct.** I read Debernardi–Lev §§3–4 and checked that Lemma 4.1 uses the zonotope only as a convex polytope with nonempty interior. The final assembly of the two bases I reconstructed rather than compared line by line.

**§6 (seven-dimensional example): geometric claims confirmed numerically,** except the claim that the body is not a lattice multi-tile. I read the earlier note's argument for that but did not referee it. The Theorem does not depend on the example.

## 2. Numerical tests

Both scripts are in this folder, need numpy, scipy and sympy, and use floating point. They are evidence, not proof.

`check_bounds.py` (about a minute) uses the hexagon with generators $(\sqrt2,0),(0,1),(1,1)$: rank 3 in $\mathbb R^2$, with $v=q=1$, so the rotation is not ergodic. A basis is known to exist here by Debernardi–Lev.

| Test | Result |
|---|---|
| Identity (1) with $G_s$ built from the formula in Lemma 2; 300 fibres, 400 points each | largest error 4e-16, $\sup\lvert G\rvert=0.99$ |
| Dual sequences, smallest synthesis / analysis bound found, clusters $\lvert j\rvert\le10;30;90;200$ | 3.0e-4 / 3.4e-4; 2.5e-4 / 2.7e-4; 2.4e-4 / 2.4e-4; 3.0e-4 / 3.0e-4 |
| $\Lambda_\omega$ on the hexagon, synthesis bound, 189; 473; 855; 1701 frequencies | 1.2e-3; 6.9e-4; 6.2e-4; 4.4e-4 |
| Same, analysis bound on 34; 105; 207; 506 test dimensions | 1.8e-2; 5.7e-3; 1.8e-3; 9.1e-4 |

The dual bounds do not decay with length. By Lemma 4 the bounds for $\Lambda_\omega$ cannot be worse than the worst dual bound, and the data respect this. This is a sharper test than the author's: it checks completeness as well as independence. The values for $\Lambda_\omega$ are still decreasing at the sizes reached, so the limit is not seen directly.

`check_example.py` (about two minutes), body of §6 with $\tau=1/\sqrt2$: 210 facets, 1512 vertices, 8936 edges, 19680 two-faces. The body and all facets are centrally symmetric. The facet vectors are exactly the six listed types, of rank $8=d+1$. Every edge direction occurs exactly once in some 2-face, so there is no segment summand.

`check_rank.py` reran and reproduced the numbers in STATUS.md.

**Known cases.** The theorem is consistent with: rank $d$ (lattice multi-tiles; Grepstad–Lev, Kolountzakis); all centrally symmetric polygons and zonotopes; dimension one, where Theorem 1 is the known case of finite unions of intervals with paired endpoints in $\mathbb Z\alpha+\mathbb Z$; and the non-existence results for the disk, the ball and the triangle, whose boundary measure cannot be paired as in (0).

## 3. Recommended edits (none essential)

1. Lemma 3, step 1: replace the citation "from memory" by the short proof above, or keep it with arXiv:2502.06202 as a second source.
2. Lemma 3, step 2: cite Alemany–Nitzan, Theorem 4.2, as an alternative to gluing. State also that $\sigma_0\le1$ may be assumed, which covers the junction with the unperturbed part $n\le0$.
3. Lemma 4: add one sentence on measurability of $z\mapsto D_z$ and $D_z^{-1}$.

## 4. Gaps

None found.

## 5. Priority

I read the relevant parts of arXiv:1212.4679, 1404.0165, 1602.00495, 1907.04561, 2511.21148 and 2612.33279 (introduction only), saw Kolountzakis (1305.2632) and Lev–Liu (1804.09920) only through abstracts and search summaries, searched arXiv listings for "Riesz basis/bases" with "exponentials" and for "bounded remainder", and ran several web searches. I did not find the theorem. The search was not exhaustive, and no complete list of papers citing Grepstad–Lev was available.

* Grepstad–Lev (1602.00495) assume the lattice is in general position throughout, equivalently $1,\alpha_1,\dots,\alpha_d$ rationally independent. The partially dense case is not covered by their statement.
* Grepstad–Lev (1404.0165) prove the bounded remainder property for zonotopes with vertices in $\mathbb Z\alpha+\mathbb Z^d$ (Corollary 1). For general convex polytopes they prove central symmetry of body and facets only as a *necessary* condition (Theorem 4), and they leave open whether their Hadwiger-type conditions suffice (§7.1). Lemma 2 gives sufficiency for polytopes with paired facets. It is short and is the natural analogue of the known lattice argument.
* Debernardi–Lev (1907.04561) need all faces to be symmetric. Kolountzakis and Lev–Liu treat lattices only.
* Etkind–Grepstad–Kolountzakis–Lev (2511.21148) again assume total irrationality and do not discuss Riesz bases of polytopes.

**How much is new.** All ingredients are known (duality, coboundary, Avdonin). The new content is the paired-facet coboundary and the removal of the irrationality hypothesis. The only example given that is outside the zonotope and lattice cases, and not reducible by removing a segment, is the 7-dimensional body of §6, for which this repository already had a basis by another construction. PROOF.md says so. Whether such an example exists in dimension 4, 5 or 6 is not addressed. This should be presented as a clean extension of Grepstad–Lev, not as a solution of the classification problem.

## 6. Not checked

* The proof of Chen–Zheng, and the preprints of Ortega-Cerdà and Wan.
* Avdonin's original 1974 paper and the Kuipers–Niederreiter book; I used later papers that quote them.
* The proof of Alemany–Nitzan's Theorem 4.2 (statement only).
* The non-multi-tiling argument in the earlier shared-axis note, and the heuristic notes in STATUS.md on rank at least $d+2$.
