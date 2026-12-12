> **ID:** `Wave 6.5` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [Dvořák (2019 workshop, re-posed 2025)](https://arxiv.org/abs/2511.02892)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_hamiltonian_eulerian_mean.py`](checks/check_hamiltonian_eulerian_mean.py), [`checks/check_hamiltonian_eulerian_second_moment.py`](checks/check_hamiltonian_eulerian_second_moment.py), [`checks/check_hamiltonian_eulerian_triangle_fusion.py`](checks/check_hamiltonian_eulerian_triangle_fusion.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/HAMILTONIAN-EULERIAN-DOUBLED-MATCHINGS.md`](supporting/HAMILTONIAN-EULERIAN-DOUBLED-MATCHINGS.md), [`supporting/HAMILTONIAN-EULERIAN-TRIANGLE-FUSION.md`](supporting/HAMILTONIAN-EULERIAN-TRIANGLE-FUSION.md), [`supporting/HAMILTONIAN-EULERIAN-SECOND-MOMENT.md`](supporting/HAMILTONIAN-EULERIAN-SECOND-MOMENT.md)
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-6-5.md)

---

# Signed Eulerian subgraphs in a union of two directed Hamiltonian cycles

**Target.** [Dvořák, Barbados 2019 #1](https://sites.google.com/site/sophiespirkl/open-problems/2019-open-problems-for-the-barbados-graph-theory-workshop): does the probability of equal even and odd Eulerian subgraph counts tend to zero in the random union of two Hamiltonian cycles? A related coefficient-nonvanishing question is [Problem 2.1 of the 2025 Cycles and Colourings list](https://arxiv.org/abs/2511.02892).

**Partial theorem (orientation-dependent first moment).** Let σ,τ be independent uniform directed Hamiltonian cycles on n vertices. Keep parallel arcs distinct. Let Z be the even-minus-odd count of Eulerian arc subsets in their directed union, including the empty subset. For odd n, E[Z]=0; for n=2s,

```math
E[Z] = 4 + 4/\binom{2s}{s} \cdot \sum_{j=0}^{s-1} \binom{2j}{j},
```

which tends to 16/3 along even n. This determines a signed mean, not the probability of Z=0. In particular the 2025 note's zero-mean remark cannot be applied to this exact cyclic orientation convention at even n: changing the signs of edge factors changes the signed variable but not the nonzero event.

## 1. Product and its single-cycle coefficients

For a directed Hamiltonian cycle σ, write

```math
P_\sigma(x)=\prod_i (x_i-x_{\sigma(i)}).
```

The coefficient of ∏x_i² in P_σ P_τ is Z: choosing the second term for a subset of arcs contributes one minus sign each and changes the baseline exponent vector (all 2s) by its incoming minus outgoing incidence at each vertex. To keep all exponents equal to 2 requires precisely an Eulerian subset. Independence of the cycles gives $`\mathbb{E}[Z]=[\prod x_i^2](\mathbb{E} P_\sigma)^2`$. Reversing σ multiplies its polynomial by (−1)^n, proving the odd-n statement.

Assume n=2s. An exponent vector α of P_σ has entries 0,1,2 with the same number k of 0s and 2s. For k=0 the coefficient is 2, from choosing all tails or all heads. For k≥1, choose a specified 0-entry as the starting point of the cyclic order. A nonzero coefficient requires alternation of the k zero and k two vertices in that order. Indeed if b_i is 1 when the second term is chosen on the arc out of i, the exponent at i is 1−b_i+b_{σ⁻¹(i)}. Thus a zero starts a run of 1 bits, and a two ends it. When alternating, the bit assignments are unique, with selected bit count k plus the number of neutral (exponent-one) vertices in the k gaps after zeros.

The probability of alternation is k!(k−1)!/(2k−1)!, by uniform cyclic order on the special vertices. Conditional on it, the 2k gaps of neutral vertices are uniformly distributed among weak compositions of 2s−2k into 2k cells (for every gap specification, any permutation of the labeled neutral vertices is possible). The signed sum over these compositions, omitting the fixed (−1)^k, is

```math
[z^{2s-2k}] (1-z)^{-k}(1+z)^{-k} = \binom{s-1}{k-1}.
```

Dividing by the total binom(2s−1,2k−1) of gap vectors and multiplying by the alternation probability yields the mean coefficient at α:

```math
\mu_k = (-1)^k k! (s-1)! (2s-2k)! / [(s-k)! (2s-1)!].
```

## 2. Sum the squares

The complementary exponent vector 2−α has the same k, so it has the same mean coefficient. There are (2s)!/[k!²(2s−2k)!] vectors with that k. For k≥1, multiplying this count by μ_k² gives 4 binom(2s−2k,s−k)/binom(2s,s); the k=0 term is 4. This yields the stated formula. For each fixed ℓ≥1, binom(2(s−ℓ),s−ℓ)/binom(2s,s) tends to 4^(−ℓ). The ratios are at most 2^(−ℓ), because successive central binomial coefficients increase by a factor at least two. Summing by dominated convergence gives the limit 4+4Σ_{ℓ≥1}4^(−ℓ)=16/3.

## Scope, novelty, and next bottleneck

The graph polynomial/Eulerian correspondence is standard Alon–Tarsi machinery; the candidate contribution is the exact first moment for this particular independent, cyclically oriented model, including its even-order constant. Searches for the exact value and the cyclic convention did not locate the formula. The probability question does not follow from a mean; even a positive bounded mean is compatible with a large zero atom. A second-moment calculation or a direct anti-concentration mechanism for Hamilton-cycle switches would be needed. No claim is made about conditional sampling of edge-disjoint cycles or the uniform simple-graph model.

Exact replay: `python3 checks/check_hamiltonian_eulerian_mean.py` enumerates single-cycle polynomials and uses independence to verify the result through n=7.

## Prior work and what is new (verification campaign)

The question is Z. Dvořák's problem 1 in the [2019 Barbados open-problem list](https://sites.google.com/site/sophiespirkl/open-problems/2019-open-problems-for-the-barbados-graph-theory-workshop) (orientation along each cycle; is Pr(EE = EO) = O(1/√n), or o(1)?), restated as Problem 2.1 of *Open problems of the 33rd Workshop on Cycles and Colourings* (ed. A. Onderko, arXiv:2511.02892, 2025), which asks whether the coefficient of $`\prod_v v^2`$ in the graph polynomial is a.a.s. nonzero and remarks that its expected value is zero in the two-Hamiltonian-cycles model (without fixing a sign convention). The coefficient–Eulerian-subgraph correspondence is the Alon–Tarsi method (N. Alon, M. Tarsi, *Colorings and orientations of graphs*, Combinatorica 12 (1992) 125–134). What this writeup adds: the exact mean of the signed count for the cycle orientation of the 2019 formulation, zero for odd n and $`4+4\binom{2s}{s}^{-1}\sum_{j<s}\binom{2j}{j}\to16/3`$ for n = 2s. The supporting files add a second-moment order, a parity (mod 4) lower bound via cycle-plus-triangles fusions (resting on the Fleischner–Stiebitz parity theorem in F. Petrov's formulation, arXiv:1512.06205), and a remark on doubled matchings. A search in December 2026 (Zenodo, web, the problem lists and arXiv:2610.41820, which cites the question) found no earlier computation of these moments; the probability question remains open.

## Reproducibility (verification campaign)

All three scripts use only the Python standard library and finish in under a second each: `checks/check_hamiltonian_eulerian_mean.py` (prints the signed means for n = 3..7), `checks/check_hamiltonian_eulerian_second_moment.py` (exact second moments and ratios, n = 7..10) and `checks/check_hamiltonian_eulerian_triangle_fusion.py` (ends `180 cubes passed including residues 1 and 2.`). The theorem above is a pure proof; the computations are SANITY-ONLY.
