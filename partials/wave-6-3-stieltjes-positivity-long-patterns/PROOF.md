> **ID:** `Wave 6.3` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2020
> **Target / Source:** [Bostan–Elvey Price–Guttmann–Maillard (2020)](https://arxiv.org/abs/2001.00393)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_stieltjes_laguerre.py`](checks/check_stieltjes_laguerre.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A uniform Hankel positivity window for long forbidden patterns

**Problem.** [The Stieltjes moment sequence conjecture for classical pattern avoidance](https://arxiv.org/abs/2001.00393) asks whether for each single forbidden pattern the avoidance counts have all leading Hankel minors of shifts 0 and 1 nonnegative (equivalently, the sequence is Stieltjes).

**Partial theorem.** For every ε>0, for all sufficiently large m, every forbidden pattern of length m has strictly positive leading Hankel minors of shifts 0 and 1 through order

```math
N = \lfloor ((1/(2 \log 3))-\varepsilon) \cdot m \log m \rfloor,
```

where log is natural and we take ε<1/(2 log 3). In particular a leading-minor refutation for a long forbidden pattern cannot be visible before a superlinear number of terms in its pattern length. This does not settle any fixed short pattern or the full conjecture.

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

## Prior art and checks

The factorial moments, Laguerre basis, and Hankel characterization are standard. [Bostan–Elvey Price–Guttmann–Maillard](https://arxiv.org/abs/2001.00393) establish the moment property for specified families and provide numerical evidence for others. Targeted searches did not locate an all-pattern positivity window of size Ω(m log m); no priority certification. The method is a perturbation theorem and does not overlap finite enumerations limited to particular short patterns.

Exact replay: `python3 check_stieltjes_laguerre.py` checks both normalized Gram identities and the weighted row bound.
