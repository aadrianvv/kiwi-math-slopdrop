# Referee report: lipschitz-controlling/STATUS.md

*AI-generated referee report, 25 December 2026. Every step was rederived by hand; the author's check.py was read but not run.*

## Verdict

| Claim | Verdict |
|---|---|
| Theorem A (condition (1) is sufficient for 1 ≤ m < d) | **Correct**, no repair needed |
| Conjecture 3 for all m < d | **Follows** from Theorem A and Theorem 1 of the source (necessity, any m, d) |
| Proposition B (m = d, extra factor (log(n+1))^{d+1}) | **Correct** |
| Lemma 2 (fixed-point criterion) and its m = 1 corollary | **Correct** |

The case m = d ≥ 2 stays open, as the text says. No later or earlier proof of the case m < d was found (limits below).

## The three attack points

**1. Capacities.** r_K ≤ 1/(2j) < r_{K−1} gives K ≥ 1 (since r₀ = 4n ≥ 4) and R^K < 2jRr₀. From ℓ_{k+1} = ℓ_k/q + j r_k one gets
λ_{k+1} = λ_k + q^{k+1} j r₀ R^{−k} = λ_k + q j r₀ 2^{−k}, so λ_k ≤ 2jRr₀ + 2qjr₀ = 3jRr₀. Also q^K ≤ R^K < λ₀ ≤ λ_K, so ℓ_K ≥ 1 and
⌈ℓ_K⌉ ≤ 2ℓ_K. A floor at level k costs less than 1 per cube. There are R^{mk} cubes of that level, and the loss is divided by q^{dk} on
the way to the root, so the total loss is at most Σ_{k=0}^{K} (Rᵐ/qᵈ)^k. The exponent is 2dm − d(2d−1) = d(2m−2d+1) ≤ −d for m ≤ d−1, and
d ≥ 2, so the ratio is at most 1/4 and the loss is below 4/3. With q^K⌈ℓ_K⌉ ≤ 6jRr₀ = 24jRn and N = 3(24jRn)ᵈ the root capacity exceeds
5/3. Correct.

**2. Induction step.** The number of small cubes, qᵈ|𝒵| ≤ qᵈ b_P, is an integer at most Σ b_{P′}, so the distribution exists. It depends on
𝒵 only, not on f. Children with b_{P′} = 0 receive nothing and the claim for them is empty. Since |c_P − c_{P′}| ≤ r_k/2 in the maximum
norm, f(c_{P′}) lies in the small cube enlarged by j r_k/2 on each side, whose side is ℓ_k/q + j r_k = ℓ_{k+1}. The index sets of different
children are disjoint because the domain cubes are half-open. At level K each unit cube has its own index and the error is at most
1/2 + j r_K/2 ≤ 3/4 < 1. At the root f(0) ∈ [−j, j]ᵈ, and ℓ₀/2 = jRr₀ ≥ j. All values are fixed before f is chosen. Correct.

**3. Reduction to finite sets.** If a ball contains infinitely many xᵢ, deletion of finitely many changes nothing. Otherwise every count is
finite, so the supremum is approached only along n → ∞, where a deleted constant divided by nᵈ tends to 0. For each j one n with at least
3(24jRn)ᵈ remaining indices is needed, and (1) supplies it. A C-Lipschitz f lies in L_j for every integer j ≥ max(C, |f(0)|). Indices never
used get arbitrary values. This is the same reduction as in the source. Correct.

## A. The source (arXiv:1704.03062v2)

- Definition: values yᵢ must work for **every** Lipschitz f, with any constant. The norm is the maximum norm; the inequality |f(xᵢ) − yᵢ| < 1
  is strict, and any fixed ε is equivalent to 1. (The task description given to me said "1-Lipschitz"; STATUS.md has the correct definition.)
- Repetitions and accumulation points are allowed. The paper itself uses k·2^{kd} copies of the point 2^k.
- Conjecture 3 is quoted correctly. Theorem 1 (necessity) holds for all m, d; Theorem 2 is the case m = 1.
- Theorem 4 (m ≤ d) assumes that for every α > 0 the set of x with #{i : |xᵢ − x| < α} < |x|^{d−m} is bounded: a density condition at every far
  point of ℝᵐ.
- The paper states no result for m < d beyond Theorem 4 and the remark that a d-controlling sequence on a line stays d-controlling in ℝᵐ. The
  remark on padding with zeros (ℝᵐ ⊂ ℝᵈ) shows that the diagonal case implies all cases m < d, as STATUS.md says. It does not give the converse.
- **What was already implicit.** The "if" part of the source's Conjecture 5 is trivial, and its proof works for a Lipschitz curve
  g: ℝ → ℝᵐ too. So Theorem 2 already covers sequences for which some Lipschitz curve collects enough points: clusters, points near a line, and,
  for m = 2, sparse thin annuli (a curve of length O(n) goes round the annulus of radius n).
- **What is new.** Sufficiency of (1) for 2 ≤ m < d with no condition on how the points are distributed. A concrete case that I could not get from
  Theorems 2 or 4: m = 2, d = 3, points filling the discs |x| ≤ n_k on a unit grid with multiplicity A_k n_k, for very sparse n_k and A_k → ∞
  slowly. A curve of length O(n) meets only O(A n²) of the A n³ points, and the condition of Theorem 4 fails between the discs.

## B. Sanity test, m = 2, d = 3

Here R = 64, q = 32 and Rᵐ/qᵈ = 1/8. For each j a single n with N = 3(1536 jn)³ indices is enough, so growth that is slow and occurs only
along a sparse sequence of n is no obstacle.

- **(ii) One small cluster.** If all points lie in one leaf cube, only one child has positive capacity at each level and it receives all small
  cubes. The value cubes then subdivide to (q^K⌈ℓ_K⌉)³ unit cubes covering every value f can take at the cluster. This is the trivial covering
  argument, with a loss of at most Σ q^{−3k}.
- **(i) Thin annulus.** The leaves met by the annulus have equal capacities. The value cube at 0 is cut up and the pieces are shared among
  them, so each leaf is responsible only for some values of f. A Lipschitz f cannot avoid them: f(0) lies in a piece given to some child, the
  enlargement forces f at that child's centre into the enlarged piece, and so on down to a leaf, where the piece is covered by unit cubes.
- **Spread is not used.** Points enter only through the number in each leaf. The one loss is by rounding: a leaf wastes fewer than ⌈ℓ_K⌉ᵈ points,
  and ℓ_K is of order 2^K ≈ (jn)^{1/(2d)}, so all R^{mK} ≈ (jn)ᵐ leaves waste about (jn)^{m+1/2}, which is below nᵈ exactly because m < d.
  Uniform spreading is the worst case for rounding, and it is covered.
- **Computation.** `lazy_check.py` (2 seconds, independent of the author's script) uses the true constants for m = 2, d = 3, with
  (j, n) = (1,1), (2,3), (1,40), (3,100) and up to about 3·10¹⁷ points stored with multiplicities. It has four configurations: thin annulus, one leaf,
  four leaves around a corner, and random cells with very uneven multiplicities. Capacities are exact. For 1500 random Lipschitz functions each it
  follows the chain selected by f. Root capacity was 29 to 41, and the selected index always had |f(xᵢ) − yᵢ| ≤ 0.688 (bound in the proof: 0.75).

## C. Proposition B and Lemma 2

**Proposition B.** With R = q = 2 and ℓ₀ = 4jr₀: 2^K < 4jr₀ = λ₀, λ_{k+1} = λ_k + 2jr₀, λ_K = 2jr₀(K+2), and q^K⌈ℓ_K⌉ ≤ 2λ_K = 16jn(K+2). The
rounding ratio is 1, so the loss is at most K+1, and N ≥ (K+2)(16jn(K+2))ᵈ gives root capacity at least 1. K = O_j(log(n+1)) gives the
exponent d+1. The reduction to finite sets works for this condition too. `lazy_check.py` confirms the parameter identities exactly for d ≤ 5.

**Lemma 2.** 1 ≤ g_l ≤ 2c + 1 + jΛ ≤ S, so g maps the grid to itself. Concatenating a maximal path to z with a monotone path from z to z′ gives
τ(z′) − τ(z) ≥ j|x_{h(z′)} − x_{h(z)}|, so g is order-preserving. At a fixed point f_l − y_l = f_l + τ + c + 1/2 − z_l ∈ [−1/2, 1/2). For m = 1,
sort the points and index them lexicographically: monotone paths are increasing in x, so Λ ≤ 2n, S = 4jn + 2j + 1 suffices, and Theorem 2 follows.

## Optional remarks for the author

- Say in one sentence that sequences carried by a Lipschitz curve (clusters, thin annuli for m = 2) already follow from Theorem 2, and give the
  disc example above as a case that needs Theorem A.

## Literature

- OpenAlex and Crossref: the paper is listed with 0 citing works.
- arXiv abstract searches (Lipschitz with "controlling"; Kupavskii with Lipschitz; "controlling sequence"), a zbMATH Open search, two web searches,
  Zenodo ("controlling Lipschitz"; Lipschitz with Kupavskii: 0 records) and the hexagonmath.org search page: no progress on Conjecture 3 found.
- Not reached: Semantic Scholar (rate limited), Google Scholar and MathSciNet (not tried), the published Mathematika text (compared only with
  arXiv v2). The hexagonmath.org and zbMATH searches were read at title level only.

## Not checked

- Theorem 1 of the source was read, not refereed in detail; "this is Conjecture 3 for m < d" relies on it.
- The author's check.py was not run.
- Whether the logarithmic power in Proposition B can be lowered, and the informal comments on hard configurations for m = d.
