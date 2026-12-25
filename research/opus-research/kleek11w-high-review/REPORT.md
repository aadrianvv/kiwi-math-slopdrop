# Referee report on `kleek11w-high/PROOF.md` (Klee K11: the largest value of wC is 2n − O(n/log n))

*AI-generated referee report; not a substitute for human peer review.* 25 December 2026.

## Verdict

**The theorem is correct.** I rederived every step looking for an error and found none; no repair is needed. The label PARTIAL is right: exact values for n ≥ 3 and
the equireciprocal class stay open.

| Item | Verdict |
|---|---|
| Lemma 1 (polytope → C^∞ symmetric body) | correct |
| Lemma 2 (deterministic greedy lemma) | correct; can be sharpened (section 4) |
| Lemma 3 (random y lies in A with probability ≥ 1/4) | correct |
| Lemma 4 (choice of the normal) | correct |
| Lemma 5 (projection tail) | correct; quoted inequality is the published one, and is proved below |
| Lemma 6 (independent set, conditioning) | correct |
| Net and final union bound | correct |
| Theorem; M(n), M_s(n) = 2n − O(n/log n) | **correct** (upper bound 2n−1 from the refereed companion file) |

Two things the text undersells: "n ≥ n₀" can be replaced by "every n ≥ 2" (section 3), and the same argument gives explicit dimensions with wC > n+1 (section 4).

## 1. The author's three points

**Lemma 4.** With β = |m|²/8 and z ∈ Z: ⟨m',y⟩ = 7|m|²/8, while ⟨m',z⟩ < |m|²/2 + β = 5|m|²/8, and ⟨m',−y⟩ < 0. So y beats every other ±y_i strictly and is the only
maximiser on K; (y,m'') is a true boundary point/normal pair. |m'|² = |m|² − 2β|m|² + β² ≤ |m|² since β ≤ 2|m|², so 0 < |m'| ≤ 1 and normalising only helps. For i ∈ I(y), m ⊥ x_i gives
⟨x_i,m''⟩ ≤ −β⟨x_i,y⟩ ≤ −s²δ/8 = −μ. For i ∉ I(y), ⟨x_i,y⟩ ≤ 0 and (A2) give ≤ −δ ≤ −μ. Only (A2), not (A1), is used here. Lemma 2's hypothesis is the exact negation of the conclusion:
spans of ≤ R elements of {±y_i} are spans of ≤ R of the y_i.

**Lemma 6.** *Random:* only y₁,…,y_N; X̃ is fixed, and the union over 𝒩 comes last. The sets S_l, the graph and T depend on the y's, so nothing may be conditioned on them; the proof avoids
this by a union bound over all *deterministic* T (≤ 2^N), and for each T over all (S,I). *Conditioning:* for fixed T, on y_i with i ∉ T. Then "there are S ⊂ T^c, |S| ≤ R, and I, |I| ≤ n−j, with
dist(y_l, …) < s" depends on y_l alone, so for l ∈ T the events are conditionally independent and the bound p^τ is legitimate. I(y_l) depends on y_l; the union over all I (≤ 2^k) covers that.
*Independent set:* each l has at most R chosen neighbours, so every v-vertex subgraph has ≤ Rv edges, the graph is 2R-degenerate, hence (2R+1)-colourable, and a class of ≥ |J|/(2R+1) vertices can be cut to exactly τ.
S_l ∩ T = ∅ holds because l ∉ S_l and an l' ∈ S_l ∩ T ⊂ J would be a neighbour. *Chernoff:* mean ≥ N/4, half of it: e^{−N/32}. *Arithmetic:* dimension ≤ (n−j)+R; (e/20) ln n ≤ n^{1/20}
holds for every n > 1 (the worst case ln n = 20 is an equality); c/2 ≥ 10n/ln n gives e^{−2n}; −2 + 2 ln 2 + o(1) < −1/2; √n/144 ≥ 1 + ln 2. All right.

**Lemma 5.** The published Lemma 2.2(a) of Dasgupta–Gupta reads: for k < d, β < 1, L the squared length of the projection of a random unit vector of R^d to k coordinates,
P(L ≤ βk/d) ≤ β^{k/2}(1 + (1−β)k/(d−k))^{(d−k)/2} ≤ exp((k/2)(1−β+ln β)). I confirmed this form through a search engine's reading of copies of the paper, not on the typeset page, so here is a proof. With g standard Gaussian, A = Σ_{i≤k}g_i²,
B = Σ_{i>k}g_i²: P(L ≤ βk/d) = P(kβB − (d−kβ)A ≥ 0) ≤ E exp t(kβB − (d−kβ)A) = (1−2tkβ)^{−(d−k)/2}(1+2t(d−kβ))^{−k/2}. For t = (1−β)/(2β(d−kβ)) the brackets are (d−k)/(d−kβ) and 1/β,
which gives the first bound; 1+x ≤ e^x gives the second. Then exp((c/2)(1−β+ln β)) ≤ (eβ)^{c/2} with β = ns²/c < 1 is what is used. Enlarging V only lowers the distance.

## 2. The remaining steps

* **Mechanism.** It is not a counting of pairs per direction. For *each* k-tuple X, k < 2n, one pair (y,m) missed by all of X is produced. As |I(y)| + |I(−y)| ≤ k, one of ±y has at most n−j vectors on its positive side;
  for these the normal is taken in x_i^⊥ (tilted slightly by −βy), the others already have ⟨x_i,y⟩ < 0. Such a normal exists at a vertex y of K unless y is close to the span of ≤ n−j+R given vectors, which is exponentially unlikely in j ln n.
  This is the anti-correlation needed: |m| ≥ s allows ⟨y,m''⟩ to be as small as about n^{−1/8}, with O still inside. For X = {±e_i}, k = 2n, it must fail and does.
* **Convexity, symmetry, O inside.** K = conv{±y_i} is an O-symmetric polytope; a.s. the y_i span Eⁿ (N ≥ n), so O ∈ int K.
* **Smoothing (Lemma 1).** I checked the feared direction of the limit. A lower bound for smooth C needs, for each X_i of size k, *one* uncovered point. The missed inequalities are strict, y is the unique maximiser of m, so
  the maximisers y_i of m on C_i tend to y, and m is *the* normal of C_i at y_i. Hence strict misses persist, and the compactness of k-tuples (repetitions allowed) makes this uniform. A miss with ⟨x,y⟩ = 0 would
  not persist, and the proof does not use one. The net argument gives such misses for every k-tuple, not only those in 𝒩: −μ + μ/2 < 0 with |y| = |m| = 1. C^∞ O-symmetric bodies are dense in the O-symmetric bodies (standard).
* **Lemma 2.** ⟨d_a,z_{a+1}⟩ = ⟨m_a,z_{a+1}⟩ since m_{a+1} ⊥ z_{a+1}; the d_a are orthogonal; |m_a| ≥ s is used only for a ≤ R. Correct.
* **Lemma 3.** The density of ⟨x,y⟩ is at most Γ(n/2)/(√π Γ((n−1)/2)) ≤ √(n/2π), so P(|⟨x,y⟩| < δ) ≤ 0.8 δ√n. Correct.
* **Net.** (1+4/μ)ⁿ ≤ (5/μ)ⁿ points; exponent 2n²(1.75 ln n + ln 320) against n³/32. Correct.
* **Count.** k+1 = 2n − 2j + 2 ≥ 2n − 80n/ln n since j ≤ 40n/ln n + 1. Correct.

## 3. For which n is it new? Is 80 honest?

2n − 80n/ln n < 2n − 2 always (40n/ln n > 1), so there is no conflict with the bounds 2n−1 and 2n−2. It exceeds n+1 only if ln n > 80(1 + 1/(n−1)), i.e. **n > e^80 ≈ 5.5·10^34**.
The constant 80 is honest: with the printed parameters each "for large n" inequality holds from ln n = 41 on (part A of the script evaluates them on a grid of ln n from 41 to 300; each is an elementary comparison that improves with n).
For ln n ≤ 80 the claimed bound is ≤ n < n+1 ≤ wC, trivially true. **So the theorem holds for every n ≥ 2, without n₀**, but as printed says nothing new below e^80. PROOF.md should state this.

*Planar case, known examples.* For n = 2 the bound is negative, consistent with the value 3. The companion's examples with wC = n+1 are particular bodies and do not conflict; its experiments suggesting n+1 were in dimensions ≤ 8.

## 4. Optional improvement (referee's remark, itself unrefereed)

**Lemma 2'.** *Lemma 2 holds already for integers R ≥ 4/s².* Proof: put u_a = |m_a|². If the greedy step is possible for a = 0,…,R−1, then |d_a| ≥ u_a/2, so u_{a+1} ≤ u_a − u_a²/4 and 1/u_{a+1} ≥ 1/u_a + 1/4. Hence 1/u_R ≥ 1 + R/4 > 1/s²,
against u_R ≥ s². ∎

Taking R = ⌈n/(ln n)³⌉, s² = 4/R makes (e n s²/c)^{c/2} = n^{−(1−o(1))c/2}, which beats 2^k ≤ 4ⁿ once c ≥ (4 ln 2 + ε)n/ln n. So **wC ≥ 2n − (8 ln 2 + ε) n/ln n** for some C, n ≥ n(ε); 8 ln 2 ≈ 5.55 replaces 80.

*Explicit dimensions.* Every estimate used is non-asymptotic, so the union bound can be evaluated at a given n with free j, s, N (part B; floating point). With Lemma 2 as printed it gives wC ≥ 1.06n at n = 10^8 and 1.18n at 10^9.
With Lemma 2' it gives wC ≥ 1.19n at n = 10^6 and 1.35n at 10^7, and nothing useful at 10^5. So M(n) > n+1 at such n; a citable claim should redo the arithmetic with exact bounds.

## 5. Computations

`nice python -B check_review.py` (17 s). A, B: above. C: 1/|m_a|² ≥ 1 + a/4 in 300 random greedy runs. D: for random K in dimensions 3, 5, 8, 12 and k between n+1 and 2n−1, an LP looks for a missed pair at vertices. For random X it was found in
all but one of 168 runs; for X = k of the 2n vectors ±e_i (perturbed) always at k ≤ 3n/2 and in 8/12, 4/12, 4/12 of the runs at k = 2n−1 for n = 5, 8, 12. This shows the mechanism at work but **does not test the theorem**:
X is not adversarial (the theorem quantifies over all X for one K), N is small, and the regime of the proof (n ≥ 10^6) is out of reach. The author's `check.py` runs and agrees.

## 6. Literature (brief)

Web searches (general; restricted to arxiv.org, zenodo.org, hexagonmath.org), OpenAlex ("equireciprocal" + convex: 11 works, none by its title about this problem; one is Klee's list itself), one arXiv query. No other work on w was found.
Related but different: illumination/Hadwiger covering ([survey](https://arxiv.org/abs/1602.06040)), where smooth bodies need exactly n+1 directions, so w really differs from the illumination number; and
[Five antipodal points and the illumination of a three-dimensional convex body](https://arxiv.org/abs/2612.08811) (December 2026), which cites Klee's Problem 11 only for antipodal points (I searched its text for "Klee", "equireciprocal", "outward normal").
*Not reached:* zbMATH Open (proxy error 502); no direct listing of hexagonmath.org or Zenodo was read. Priority remains provisional.

## 7. Not checked

The upper bounds of the companion file (I read the proof of Theorem 1 and saw no problem, and relied on its referee for the rest); Klee's original mimeograph; the typeset page of Dasgupta–Gupta; exact arithmetic for section 4; the equireciprocal class.

## 8. Suggested edits (none essential)

State the theorem for all n ≥ 2 and say it is new only for n > e^80, or adopt Lemma 2'; include the short proof of Lemma 5; explain in one line that T is summed over deterministic sets because the S_l depend on the y's.
