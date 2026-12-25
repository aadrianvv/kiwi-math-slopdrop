# Klee's K11, last PROBLEM: the largest value of wC is 2n − O(n/log n)

*AI-generated research draft; not peer reviewed, not refereed.* Companion to `../kleek11w/PROOF.md`, whose Theorem 1 gives the upper bound quoted here.

## 1. Source and verdict

V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), K11, printed p. 30
([2010 retyped edition](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf)).
C is a smooth convex body in Eⁿ with O in its interior, B its boundary, n_y the unit outward normal at y ∈ B, H_x = {y ∈ B : ⟨x,y⟩ > 0},
N_x = {y ∈ B : ⟨x,n_y⟩ > 0}, and "let wC denote the smallest integer k such that B can be covered by k sets of the form H_x ∩ N_x".

> "PROBLEM: For each n, determine the largest possible value of wC for n-dimensional smooth convex bodies having O as an interior point. Perform the
> same task for n-dimensional smooth convex bodies which are symmetric about O, and for those which have O as an equireciprocal point."

Let M(n), M_s(n) be the largest values for the first and second class. Companion file: n+1 ≤ M_s(n) ≤ M(n) ≤ 2n−1.

**Theorem.** There is n₀ such that for every n ≥ n₀ some O-symmetric convex body C ⊂ Eⁿ with C^∞ boundary has wC ≥ 2n − 80n/ln n.
Hence M(n) = 2n − O(n/log n) and M_s(n) = 2n − O(n/log n).

**Verdict: PARTIAL.** For the first two classes the value is found asymptotically, with constant 2. The guess M(n) = n+1, true for n = 2 and
suggested by small experiments, is false for large n. *Not claimed:* exact values for n ≥ 3; an explicit n with M(n) > n+1; the equireciprocal
class. The proof is probabilistic and gives no explicit body.

## 2. Reduction to a polytope

G(K) is the set of pairs (y,m), y ∈ ∂K, m a unit outward normal of K at y. A set X of vectors *misses* (y,m) if every x ∈ X has ⟨x,y⟩ < 0 or ⟨x,m⟩ < 0.

**Lemma 1.** Let K = −K be a polytope with O inside such that every set X of at most k unit vectors misses some (y,m) ∈ G(K) for which y is the *only* maximiser
of ⟨m,·⟩ on K. Then some O-symmetric C with C^∞ boundary has wC ≥ k+1.
*Proof.* O-symmetric bodies with C^∞ boundary are dense; let C_i → K be such. If wC_i ≤ k for all i, take k unit vectors X_i (repetitions allowed) giving a cover of ∂C_i, and pass to a
subsequence with X_i → X. X misses some (y,m) as in the hypothesis. Let y_i ∈ C_i maximise ⟨m,·⟩ on C_i. Then y_i → y by uniqueness, and m is the normal of C_i at y_i. For each x ∈ X one of
⟨x,y⟩, ⟨x,m⟩ is negative, so for large i no vector of X_i has positive products with both y_i and m: y_i is not covered, a contradiction. ∎

## 3. A deterministic lemma

**Lemma 2.** Let L ⊂ Eⁿ be a subspace, y a unit vector, Z a finite set of unit vectors, 0 < s < 1, R ≥ 4/s⁴ an integer. Suppose dist(y, L + span Z') ≥ s for every Z' ⊂ Z with
|Z'| ≤ R. Then there is m ∈ L^⊥ with s² ≤ |m|² = ⟨m,y⟩ ≤ 1 and ⟨m,z⟩ < |m|²/2 for all z ∈ Z.
*Proof.* Let m₀ be the projection of y to L^⊥. Given the projection m_a of y to (L + span{z₁,…,z_a})^⊥, a ≤ R, we have |m_a| ≥ s and ⟨m_a,y⟩ = |m_a|². If m = m_a is not as required, pick
z_{a+1} ∈ Z with ⟨m_a,z_{a+1}⟩ ≥ |m_a|²/2 ≥ s²/2 and continue. Suppose this happens for all a = 0,…,R−1. The vectors d_a = m_a − m_{a+1} (0 ≤ a < R) are pairwise orthogonal and
Σ|d_a|² = |m₀|² − |m_R|² ≤ 1 − s² < 1. But m_{a+1} ⊥ z_{a+1}, so ⟨d_a,z_{a+1}⟩ ≥ s²/2, |d_a|² ≥ s⁴/4 and Σ|d_a|² ≥ Rs⁴/4 ≥ 1, a contradiction. ∎

## 4. Set-up

Let n be large and put
* j = ⌈40n/ln n⌉, k = 2(n−j)+1, s = n^{−1/8}, R = ⌈4√n⌉ (so R ≥ 4/s⁴), N = n³,
* δ = n^{−3/2}/8, μ = s²δ/8 = n^{−7/4}/64.

Let y₁,…,y_N be independent and uniform on S^{n−1}, K = conv{±y₁,…,±y_N}; almost surely O ∈ int K. We show that with positive probability K satisfies the hypothesis of Lemma 1
for this k. As k+1 = 2n−2j+2 ≥ 2n − 80n/ln n, this proves the Theorem.

**Net.** S^{n−1} has a (μ/2)-net with at most (5/μ)ⁿ points. So there is a set 𝒩 of at most (5/μ)^{nk} = exp(O(n² ln n)) k-tuples of unit vectors such that each k-tuple X of unit vectors has some
X̃ ∈ 𝒩 with |x_i − x̃_i| ≤ μ/2 for all i. Call X̃ *μ-missed* if there is (y,m) ∈ G(K), y the only maximiser of ⟨m,·⟩ on K, with ⟨x̃_i,y⟩ ≤ −μ or ⟨x̃_i,m⟩ ≤ −μ for every i. Then X misses (y,m), because
|y|, |m| ≤ 1. So it suffices that every X̃ ∈ 𝒩 is μ-missed.

**Fix (x₁,…,x_k) = X̃ ∈ 𝒩.** For y ∈ S^{n−1} let I(y) = {i : ⟨x_i,y⟩ > 0}, L(y) = span{x_i : i ∈ I(y)}, and let A be the set of y with

 (A1) |I(y)| ≤ n−j, and (A2) |⟨x_i,y⟩| ≥ δ for all i.

**Lemma 3.** A uniform random y lies in A with probability ≥ 1/4.
*Proof.* |I(y)| + |I(−y)| ≤ k = 2(n−j)+1, so y or −y satisfies (A1); hence (A1) has probability ≥ 1/2. The density of ⟨x_i,y⟩ is at most √(n/2π), so P(|⟨x_i,y⟩| < δ) ≤ δ√n; summing over k ≤ 2n
indices, (A2) fails with probability ≤ 2n·√n·n^{−3/2}/8 = 1/4. ∎

**Lemma 4.** Suppose X̃ is not μ-missed. Then for every l with y_l ∈ A there is S_l ⊂ {1,…,N}∖{l}, |S_l| ≤ R, with dist(y_l, L(y_l) + span{y_i : i ∈ S_l}) < s.
*Proof.* Let y = y_l ∈ A and suppose there is no such S_l. Apply Lemma 2 with L = L(y), Z = {±y_i : i ≠ l}: there is m ∈ L(y)^⊥ with s² ≤ |m|² = ⟨m,y⟩ ≤ 1 and ⟨m,z⟩ < |m|²/2 on Z. Put β = |m|²/8,
m' = m − βy. For z ∈ Z, ⟨m',y−z⟩ > |m|²/2 − 2β > 0; also ⟨m',2y⟩ = 2(|m|² − β) > 0. So y is the only maximiser of ⟨m',·⟩ on K. Moreover |m'|² = |m|² − 2β|m|² + β² ≤ |m|² ≤ 1. Let m'' = m'/|m'|.
If i ∈ I(y), then ⟨x_i,m⟩ = 0 and ⟨x_i,y⟩ ≥ δ, so ⟨x_i,m''⟩ ≤ −βδ ≤ −s²δ/8 = −μ. If i ∉ I(y), then ⟨x_i,y⟩ ≤ −δ ≤ −μ by (A2). So X̃ is μ-missed, a contradiction. ∎

## 5. The probability estimate

**Lemma 5.** Let V be a subspace with dim V ≤ n−c, 1 ≤ c < n, and e n s²/c ≤ 1. For y uniform on S^{n−1}, P(dist(y,V) < s) ≤ (e n s²/c)^{c/2}.
*Proof.* Enlarging V, assume dim V = n−c. Then dist(y,V) is the length of the projection of y to a c-dimensional subspace, and Lemma 2.2 of S. Dasgupta and A. Gupta (Random Structures Algorithms 22 (2003)
60–65; quoted from memory, also immediate from Chernoff's method for Gaussian vectors) gives P(dist² ≤ βc/n) ≤ exp((c/2)(1 − β + ln β)) ≤ (eβ)^{c/2} for β < 1. Take β = ns²/c. ∎

**Lemma 6.** For large n and every X̃ ∈ 𝒩, P(X̃ is not μ-missed) ≤ 2e^{−N/32}.
*Proof.* Let J = {l : y_l ∈ A}. By Lemma 3 and Chernoff's inequality P(|J| < N/8) ≤ e^{−N/32}. Suppose |J| ≥ N/8 and X̃ is not μ-missed. Take S_l (l ∈ J) from Lemma 4 and join l, l' ∈ J if l' ∈ S_l or l ∈ S_{l'}. A subgraph on
v vertices has at most Rv edges, so a vertex of degree ≤ 2R; the graph is (2R+1)-colourable and has an independent set T with exactly τ = ⌈N/(8(2R+1))⌉ vertices. Then S_l ∩ T = ∅ for l ∈ T.

So for some τ-element T ⊂ {1,…,N} the following event occurs: *for each l ∈ T there are S_l ⊂ {1,…,N}∖T, |S_l| ≤ R, and I ⊂ {1,…,k}, |I| ≤ n−j, with dist(y_l, span{x_i : i ∈ I} + span{y_i : i ∈ S_l}) < s.* Fix T and condition on all
y_i, i ∉ T. The y_l, l ∈ T, are still independent and uniform. For given S_l, I the subspace is fixed, of dimension ≤ n−c with c = j−R. There are at most (N+1)^R 2^k choices of (S_l,I). By Lemma 5 the conditional probability of the event is at most p^τ,
p = (N+1)^R 2^k (e n s²/c)^{c/2}.

For large n, c ≥ 20n/ln n, so e n s²/c ≤ (e/20) n^{−1/4} ln n ≤ n^{−1/5} and (e n s²/c)^{c/2} ≤ exp(−(1/5) ln n · 10n/ln n) = e^{−2n}. Also 2^k ≤ e^{1.39n} and (N+1)^R = e^{O(√n ln n)}. Hence p ≤ e^{−n/2}. As 2R+1 ≤ 9√n,
τ ≥ N/(72√n). Summing over at most 2^N sets T gives a probability ≤ 2^N e^{−√n N/144} ≤ e^{−N}. ∎

**End of the proof.** The expected number of X̃ ∈ 𝒩 that are not μ-missed is at most exp(O(n² ln n))·2e^{−n³/32} < 1 for large n. So with positive probability every X̃ ∈ 𝒩 is μ-missed. ∎

## 6. Remarks, checks, search

* For k = 2n the vectors ±e_i cover every pair with ⟨y,m⟩ > 0, so 2n is a natural barrier. The proof uses that for k < 2n vectors either y or −y has fewer than n vectors on its positive side.
* Open here: the exact values for n ≥ 3 (for n = 3: 4 or 5 in the first class) and the equireciprocal class. The constants 80 and n₀ were not optimised.
* `check.py` (sanity checks only, not part of the proof): evaluates the union bound for given n, tests Lemma 2 on random instances, compares Lemma 5 with Monte Carlo.
* Literature: only the searches listed in the companion file; nothing on w was found. Priority is provisional.

## Remarks added after the review

An independent AI referee rederived every step looking for an error and found **the theorem correct, with no
repair needed** ([report](../kleek11w-high-review/REPORT.md)). Not human peer review. The edits below have not
been carried out in the text above.

1. **Lemma 4 (choice of normal):** correct; the tilted normal has y as its only maximiser and the miss margins
   hold. **Lemma 6 (conditioning):** correct; the set T depends on the random points, but the proof sums over all
   fixed T and conditions only on points outside T, so the events for l ∈ T are independent. **Lemma 5:** the
   quoted Dasgupta–Gupta bound matches the published form as reported by a search engine (the typeset page was not
   seen); the report contains a short self-contained proof, which should be included.
2. **Smoothing** does not damage the lower bound: each k-tuple needs only one uncovered point, the misses are
   strict, and compactness makes this uniform. The body is convex, O-symmetric and C^∞ with O inside.
3. **Range of n (say this plainly).** The constant 80 is honest, but as printed the bound beats n+1 only for
   n > e^80 ≈ 5.5·10³⁴. The theorem holds for every n ≥ 2, so n₀ can be dropped; for ln n ≤ 80 it follows from
   wC ≥ n+1.
4. **Optional improvement (the referee's, unrefereed).** Lemma 2 already holds with R ≥ 4/s² instead of 4/s⁴,
   which gives wC ≥ 2n − (8 ln 2 + ε)n/ln n for large n. Floating-point evaluation of the union bound gives
   wC ≥ 1.06n at n = 10⁸ with the printed lemma and 1.19n at n = 10⁶ with the sharper one; redo in exact
   arithmetic before citing.
5. **Consistency:** no conflict with 2n−1, 2n−2, the planar value 3 or the companion examples.
6. **Literature.** No other work on w found (web incl. arXiv, Zenodo, hexagonmath.org; OpenAlex).
   arXiv:2612.08811 cites Klee's Problem 11 only for antipodal points. zbMATH Open was not reached. Priority is
   provisional. Not checked: Klee's original mimeograph; exact arithmetic for explicit dimensions.
