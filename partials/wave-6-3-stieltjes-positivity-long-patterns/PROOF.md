> **ID:** `Wave 6.3` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2020
> **Target / Source:** [Bostan–Elvey Price–Guttmann–Maillard (2020)](https://arxiv.org/abs/2001.00393)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_stieltjes_laguerre.py`](checks/check_stieltjes_laguerre.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-6-3.md)

---

# A uniform Hankel positivity window for long forbidden patterns

**Problem.** Bostan, Elvey Price, Guttmann and Maillard, *Stieltjes moment sequences for pattern-avoiding permutations*, Electron. J. Combin. 27(4) (2020) P4.20 ([arXiv:2001.00393](https://arxiv.org/abs/2001.00393)), Final remarks, Remark 1, state the **Open question**: "Is it the case that, for every permutation π, the sequence (Av_n(π))_{n≥0} is a Stieltjes moment sequence?" (According to V. Vatter, [arXiv:2602.16355](https://arxiv.org/abs/2602.16355), Question 2.7, the question goes back to A. Elvey Price's PhD thesis, p. 227.) A sequence is a Stieltjes moment sequence iff the Hankel matrices H_N^(0)=(a_{i+j})_{0≤i,j<N} and H_N^(1)=(a_{i+j+1})_{0≤i,j<N} are positive semidefinite for every N; strict positivity of all their leading principal minors is a sufficient condition.

**Partial theorem.** Let a_k = Av_k(π) be the number of permutations of length k avoiding a fixed pattern π of length m. For every ε with 0<ε<1/(2 log 3) there is m_0(ε) such that for every m ≥ m_0(ε) and *every* pattern π of length m, the matrices H_N^(0) and H_N^(1) are positive definite (so all their leading principal minors are strictly positive) for every N up to

```math
N = \lfloor ((1/(2 \log 3))-\varepsilon) \cdot m \log m \rfloor,
```

where log is natural. In particular a leading-minor refutation for a long forbidden pattern cannot be visible before a superlinear number of terms in its pattern length. This does not settle any fixed short pattern or the full conjecture.

## 1. Uniform comparison to factorial moments

Write a_k for the number of avoiders of length k of a pattern of length m. If k<m, a_k=k!. Otherwise, on a uniformly random k-permutation, each specified set of m positions forms the forbidden pattern with probability 1/m!. By the union bound,

```math
0 \le k!-a_k \le k! \binom{k}{m}/m!.
```

Consider either Hankel matrix of order N, on i,j=0,…,N−1 with shift s=0 or 1. Divide row i by i! and column j by j!, a positive diagonal congruence. It is now the normalized factorial moment matrix G with entries (i+j+s)!/(i!j!), minus an error E. Because k=i+j+s≤2N−1,

```math
0 \le E_{ij} \le 2N \cdot 2^{i+j} \cdot \frac{(2N)^m}{(m!)^2}.
```

Indeed k!/(i!j!)=(i+j+1)^s binom(i+j,i) for s=0,1, and binom(k,m)≤(2N)^m/m!. We keep the i+j exponent for the basis change below.

## 2. Lower eigenvalue bound with Laguerre polynomials

The normalized factorial matrix is the Gram matrix of the monomials x^i/i! under the inner product with weight x^s exp(−x) on [0,∞). Define the associated Laguerre polynomial by the Rodrigues formula

```math
L_j^{s}(x) = x^{-s} \exp(x)/j! \cdot (d/dx)^j [\exp(-x) x^{j+s}].
```

Expansion by the product rule gives L_j^(s)(x)=Σ_{k=0}^j (−1)^k binom(j+s,j−k) x^k/k!. Integration by parts j times shows it is orthogonal to every lower-degree polynomial: the derivatives up to j−1 of the weighted monomial vanish at zero, and exponential decay removes the infinite endpoints. Its squared norm is (j+s)!/j!, by the same integration by parts and the fact its j-th derivative is (−1)^j. Thus if A is the triangular matrix with rows these coefficients in the normalized monomial basis, A G Aᵀ is diagonal with entries ≥1. The weighted sum Σ_k |A_jk|·2^k is 3^j for s=0 and (3^(j+1)−1)/2 for s=1. Both are at most 3^N. Hence the absolute value of each entry of A E Aᵀ is at most 2N·9^N·(2N)^m/(m!)², by applying the two weighted bounds to the entrywise estimate on E. Its operator norm is at most N times this, while A G Aᵀ has every eigenvalue at least 1.

As A is invertible, an explicit sufficient condition for strict positivity of the whole normalized Hankel matrix is

```math
2 N^2 \cdot 9^N \cdot (2N)^m/(m!)^2 < 1.
```

Then all leading minors of size at most N are positive for the original matrices as well. If N=floor(c m log m) with c<1/(2 log 3), the logarithm of the left side is at most

```math
(2 c \log 3 - 1) m \log m + m \log \log m + O(m+\log N),
```

using m!≥(m/e)^m. This tends to −∞ and proves the theorem.

The same proof works uniformly for avoidance of a family of at most exp(O(m)) forbidden patterns, all of length at least m, by an extra union bound: when k≥m their probabilities are bounded by k^m/(m!)² for each pattern of length ≥m once k/(m+1)²<1. That inequality holds in the displayed window. This corollary is also a finite positivity window, not a full moment theorem.

## Prior work and what is new

The factorial moments k! = ∫_0^∞ x^k e^(−x) dx, the Laguerre orthogonal basis and the Hankel characterization of Stieltjes moment sequences are standard. The question is the open question of [Bostan–Elvey Price–Guttmann–Maillard](https://arxiv.org/abs/2001.00393) (Remark 1), who prove the Stieltjes property for Av(12…k) (via Rains's work) and Av(1342) and give numerical evidence for Av(1324); Clisby–Conway–Guttmann–Inoue ([arXiv:2109.13485](https://arxiv.org/abs/2109.13485)) give numerical evidence for all sixteen length-5 Wilf classes. A trivial window N ≲ m/2 holds because a_k = k! for k < m, so the Hankel matrices of order N with 2N−1+s < m are factorial moment matrices. What this note adds is the uniform perturbation bound: one union bound plus the Laguerre diagonalization extends that window by a factor of order log m, for all patterns of length m at once. It says nothing about any fixed pattern and does not answer the open question. Searches of arXiv, Zenodo and the web (December 2026; see the review report) found no earlier statement of such a uniform window.

## Reproducibility

Computation role: SANITY-ONLY. The proof uses no computation; the Laguerre identities are proved in Section 2. From the entry directory, `python3 checks/check_stieltjes_laguerre.py` (Python 3, standard library only, under 0.1 s) checks exactly, for s = 0, 1 and orders N ≤ 10, that A G Aᵀ = diag((j+s)!/j!) and the two weighted row sums Σ_k |A_jk| 2^k. Expected output: `Exact Laguerre/Hankel diagonalization and weighted row sums checked through order ten.`
