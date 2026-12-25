# Lipschitz-controlling sequences: the Kupavskii–Pach–Tardos conjecture holds for all m < d

*AI-generated research draft, not peer reviewed. 25 December 2026.*

## Source question

A. Kupavskii, J. Pach, G. Tardos, *Controlling Lipschitz functions*, Mathematika 64 (2018),
[doi:10.1112/S0025579318000311](https://doi.org/10.1112/s0025579318000311), [arXiv:1704.03062](https://arxiv.org/abs/1704.03062).
A sequence (xᵢ)_{i∈I} in ℝᵐ is *d-controlling* if one can choose yᵢ ∈ ℝᵈ such that every Lipschitz f: ℝᵐ → ℝᵈ (with any Lipschitz
constant) satisfies |f(xᵢ) − yᵢ| < 1 for some i. Here |·| is the maximum norm.

> **Conjecture 3.** Let m, d be positive integers, m ≤ d. A sequence of points (xᵢ)_{i∈I} in ℝᵐ is d-controlling if and only if
> sup_{n∈ℕ} |{i ∈ I : |xᵢ| ≤ n}| / nᵈ = ∞.  (1)

The paper proves that (1) is necessary (Theorem 1), that it is sufficient for m = 1 (Theorem 2), and that a stronger, locally uniform
density condition is sufficient for m ≤ d (Theorem 4). It says: "We cannot prove this conjecture for m > 1".

## Verdict

**Partial. The conjecture is proved here for every pair m < d. The diagonal case m = d ≥ 2 remains open.** The diagonal case is the
strongest one: ℝᵐ ⊂ ℝᵈ, so the conjecture for (d, d) would imply it for all (m, d) with m ≤ d.

- **Theorem A.** If 1 ≤ m < d, every sequence in ℝᵐ satisfying (1) is d-controlling.
- **Proposition B (m = d).** If sup_n |{i : |xᵢ| ≤ n}| / (nᵈ (log(n+1))^{d+1}) = ∞, then (xᵢ) ⊂ ℝᵈ is d-controlling.
- **Lemma 2** is a fixed-point criterion valid for all m and d. It is offered as a tool for the diagonal case.

## Reduction to finite sets

For an integer j ≥ 1 let L_j be the set of j-Lipschitz f: ℝᵐ → ℝᵈ with |f(0)| ≤ j. Every Lipschitz function lies in some L_j. As in
the source paper it is enough to show, for each j and each sequence satisfying the density condition, that some *finite* set of indices
can be given values yᵢ controlling all of L_j. One then treats j = 1, 2, … in turn with disjoint finite index sets, because deleting
finitely many indices preserves the condition. (If some ball contains infinitely many xᵢ, this is clear. Otherwise all counts are
finite, the supremum is infinite only through arbitrarily large n, and subtracting a constant from the counts changes nothing.)

So Theorem A follows from:

> **Proposition 1.** Let 1 ≤ m < d, R = 2^{2d}, j, n ≥ 1 integers, N = 3(24jRn)ᵈ. Any N points x₁,…,x_N (repetitions allowed) of
> [−n, n]ᵐ can be given values yᵢ ∈ ℝᵈ such that every f ∈ L_j satisfies |f(xᵢ) − yᵢ| < 1 for some i.

## Proof of Proposition 1

**Parameters.** Let q = R/2 = 2^{2d−1}, r₀ = 4n and r_k = r₀R^{−k}. Let K be the least integer with r_K ≤ 1/(2j). Then K ≥ 1 and
R^K < 2jRr₀. Put

  ℓ₀ = 2jRr₀,  ℓ_{k+1} = ℓ_k/q + j r_k.

With λ_k = q^k ℓ_k this reads λ_{k+1} = λ_k + q·j r₀·(q/R)^k = λ_k + q j r₀ 2^{−k}. Hence λ_k ≤ λ₀ + 2qjr₀ = 3jRr₀ for all k. Also
q^K ≤ R^K < 2jRr₀ = λ₀ ≤ λ_K, so ℓ_K ≥ 1.

**Cubes in the domain.** Let P₀ = [−2n, 2n)ᵐ, a cube of side r₀ centred at 0 that contains all xᵢ. A cube of level k has side r_k and is
divided into Rᵐ half-open cubes of level k+1, its children. There are R^{mk} cubes of level k. Write c_P for the centre of P. If P′ is a
child of P then |c_P − c_{P′}| ≤ r_k/2, so |f(c_P) − f(c_{P′})| ≤ j r_k/2 for f ∈ L_j.

**Capacities.** For P of level K let b_P = ⌊#{i : xᵢ ∈ P} / ⌈ℓ_K⌉ᵈ⌋. For P of level k < K let b_P = ⌊(Σ b_{P′})/qᵈ⌋, summed over the
children P′ of P.

**Claim.** Let P have level k, and let 𝒵 be any family of at most b_P closed cubes of side ℓ_k in ℝᵈ. Then values yᵢ can be chosen for
the indices with xᵢ ∈ P such that every j-Lipschitz f with f(c_P) ∈ ∪𝒵 satisfies |f(xᵢ) − yᵢ| < 1 for some such i.

*Level K.* Each cube of 𝒵 is covered by ⌈ℓ_K⌉ᵈ closed cubes of side 1. By definition of b_P there are enough indices with xᵢ ∈ P to give
each unit cube its own index i, and we let yᵢ be its centre. If f(c_P) lies in the unit cube belonging to i, then |f(c_P) − yᵢ| ≤ 1/2 and
|f(xᵢ) − f(c_P)| ≤ j r_K/2 ≤ 1/4, so |f(xᵢ) − yᵢ| ≤ 3/4.

*Level k < K, assuming level k+1.* Divide each cube of 𝒵 into qᵈ closed cubes of side ℓ_k/q. This gives at most qᵈ b_P ≤ Σ b_{P′}
small cubes. Distribute them among the children so that P′ receives at most b_{P′}. Enlarge each small cube by j r_k/2 in all directions.
It becomes a cube of side ℓ_k/q + j r_k = ℓ_{k+1}. Apply the claim to each child with the enlarged cubes it received; the children are
disjoint, so the choices do not interfere. If f(c_P) ∈ ∪𝒵, then f(c_P) lies in a small cube Z given to some child P′. Hence f(c_{P′})
lies in the enlargement of Z, and f is controlled by an index with xᵢ ∈ P′. ∎

**The root has capacity at least 1.** Since ⌊t⌋ ≥ t − 1 and there are R^{mk} cubes of level k, unrolling the definition gives

  b_{P₀} ≥ N/(q^{dK}⌈ℓ_K⌉ᵈ) − Σ_{k=0}^{K} (Rᵐ/qᵈ)^k.

Because m ≤ d − 1, Rᵐ/qᵈ = 2^{2dm − d(2d−1)} ≤ 2^{−d} ≤ 1/4, so the sum is less than 4/3. Because ℓ_K ≥ 1,
q^K⌈ℓ_K⌉ ≤ 2q^Kℓ_K = 2λ_K ≤ 6jRr₀ = 24jRn. Therefore b_{P₀} > 3 − 4/3 > 1.

**Conclusion.** Apply the claim to P₀ and the single cube of side ℓ₀ centred at 0. For f ∈ L_j, |f(c_{P₀})| = |f(0)| ≤ j ≤ ℓ₀/2, so f is
controlled. ∎

**Theorem A** follows. Given j, condition (1) provides n with at least 3(24jRn)ᵈ indices satisfying |xᵢ| ≤ n; apply Proposition 1 to that
many of them. Together with Theorem 1 of the source paper (necessity), this is Conjecture 3 for m < d.

**Where m < d is used.** The value cubes must shrink more slowly than the domain cubes (q < R), so that the Lipschitz error j r_k is
summable relative to ℓ_k. The rounding error is summable only if Rᵐ < qᵈ. Both are possible exactly when m < d.

## The diagonal case m = d

**Proof of Proposition B.** Use the same construction with R = q = 2, r₀ = 4n, ℓ₀ = 4jr₀ and K least with r_K ≤ 1/(2j). Now
λ_{k+1} = λ_k + 2jr₀, so λ_K = 2jr₀(K+2). Also 2^K < 4jr₀ = λ₀, so ℓ_K ≥ 1. The claim and its proof are unchanged. The rounding sum is
now K + 1, so b_{P₀} ≥ N/(2λ_K)ᵈ − (K+1) ≥ 1 as soon as N ≥ (K+2)(16jn(K+2))ᵈ. Since K ≤ C_j log(n+1), this is at most
C_{j,d} nᵈ (log(n+1))^{d+1}. ∎

> **Lemma 2.** Let m, d, j, n, S be positive integers and h an injective map from the grid {1,…,S}ᵈ to indices i with |xᵢ| ≤ n, where
> xᵢ ∈ ℝᵐ. Suppose every monotone lattice path z₀, z₁, … in the grid (steps +e_l) satisfies Σ|x_{h(z_{s+1})} − x_{h(z_s)}| ≤ Λ, and
> S ≥ 2(jn + j) + 1 + jΛ. Then values can be given to the points x_{h(z)} so that they control L_j.

*Proof.* Let τ(z) be the maximum, over monotone lattice paths from (1,…,1) to z, of j times the sum above, and let c = jn + j. Put
y_{h(z)} = z − (τ(z) + c + 1/2)(1,…,1). For f ∈ L_j define g(z)_l = ⌊f_l(x_{h(z)}) + τ(z) + c + 1⌋. Since |f_l| ≤ c on [−n, n]ᵐ and
0 ≤ τ ≤ jΛ, g maps the grid to itself. If z ≤ z′ coordinatewise, a monotone path from z to z′ gives
τ(z′) − τ(z) ≥ j|x_{h(z′)} − x_{h(z)}| ≥ |f_l(x_{h(z′)}) − f_l(x_{h(z)})|, so g(z) ≤ g(z′). By the Knaster–Tarski theorem g has a fixed
point z. Then z_l ≤ f_l(x_{h(z)}) + τ(z) + c + 1 < z_l + 1 for every l, which says |f(x_{h(z)}) − y_{h(z)}| ≤ 1/2. ∎

For m = 1, ordering the points on the line and taking h lexicographic gives Λ ≤ 2n, which recovers Theorem 2 of the source paper.
The diagonal case would follow if every set of A·nᵈ points of [−n, n]ᵈ, with A = A(j, d) large enough, admitted such an h. I could not
decide this. The hard configurations have low-density holes at every dyadic scale along a common curve, where a monotone path can pay for
all scales at once.

## Not claimed

- The case m = d ≥ 2 of Conjecture 3, in either direction. The logarithmic power in Proposition B is not claimed to be sharp.
- Conjecture 5 of the source paper (m > d).
- Novelty beyond the search below.

## Literature searched (25 December 2026)

OpenAlex title searches (the source paper is listed with no citing works), one title-level query each in Crossref and zbMATH, arXiv
abstract searches for "controlling Lipschitz", "d-controlling" and related phrases, and a text search of this repository. No later work on
the conjecture was found.

## Verification

`python3 check.py` (needs numpy; one to two minutes). Parts 1 and 2 check the parameter inequalities of Proposition 1 in exact arithmetic for
a range of m, d, j, n. Parts 3 and 4 are floating-point sanity tests and are not part of the proof. Part 3 builds the values yᵢ as in the
proof for m = 1, d = 2 (uniform, Cantor and clustered points) and tests 300 Lipschitz functions per point set, 100 of them chosen greedily
to avoid the values. Part 4 tests Lemma 2. The last line of the output should be `all assertions passed`.

## Remarks added after the review

An independent AI referee tried to break the proofs and found **Theorem A, Proposition B and Lemma 2 correct, with
no repair needed** ([report](../lipschitz-review/REPORT.md)). The case m = d ≥ 2 is still open, as stated above.
Not human peer review.

1. **Capacity recursion:** the total rounding loss is below 4/3, because Rᵐ/qᵈ ≤ 2^{−d} ≤ 1/4, so the root
   capacity exceeds 5/3. **Induction step:** the distribution of small cubes does not depend on f, children use
   disjoint indices, and the final error is at most 3/4. **Reduction to finite sets:** fine, and the same as in
   the source.
2. **Source (arXiv v2).** The definition covers Lipschitz functions with any constant; repeated and accumulating
   points are allowed. **What is new:** sufficiency for 2 ≤ m < d with no condition on how the points are
   distributed. **Already covered by the source's Theorem 2:** sequences carried by a Lipschitz curve (clusters;
   thin annuli when m = 2). A case that needs Theorem A: sparse filled discs for m = 2, d = 3; a sentence on this
   could be added.
3. **Sanity test (m = 2, d = 3).** The proof uses only the number of points in each smallest cube, so it does not
   need spread-out points. The referee's script used the true constants on four point configurations with 1500
   random Lipschitz functions per setting: the error never exceeded 0.688, against the proof bound 0.75.
4. **Literature.** No progress on Conjecture 3 found: OpenAlex and Crossref list no citing works; arXiv, zbMATH,
   Zenodo and web searches found nothing, mostly at title level. Not tried: Google Scholar, MathSciNet; the
   published Mathematika text was not seen.
5. **Not checked:** the source's Theorem 1 in detail; sharpness of the logarithmic power in Proposition B; the
   informal remarks on m = d.
