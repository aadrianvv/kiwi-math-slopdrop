> **ID:** `Wave 57.5` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [MathOverflow 468413](https://mathoverflow.net/q/468413)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Checked prior concrete counterexamples and the Newton expansion; not the retained classifications or infinite families. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Credits open-math-agents Lean proof (Nov 29–30, 2026) for finite shifted-LC/palindromicity/even-real-rootedness counterexamples; retained scope is full classification and infinite refutations.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-57-5.md)

---

# Palindromicity classification and root counterexamples for nested binomials

**Target.** In [CHUAKS’s MathOverflow question MO468413](https://mathoverflow.net/questions/468413/a-weight-formula-for-subgraphs-of-k-n-and-log-concavity-of-nested-binomial-coe), write `p(n)=binom(binom(n,t),d)=Σ_k A_k binom(n,k)`, `N=td`, `f(x)=Σ_k A_k x^{N-k}`, and `h(x)=f(x−1)`. The published post proposes even-t real-rootedness of f and log-concavity and palindromicity of h. The following answers all three assertions in the stated scopes:
* h is palindromic after removing its initial power of x exactly when t is even or min(t,d)=1.
* For every even t≥4, already f at d=2 has exactly one real root; for odd t≥3 it has none. In particular the proposed even-t real-rootedness is false for an infinite family.
* For each fixed odd t≥3, the first three coefficients of h violate log-concavity for every sufficiently large d. In particular t=3,d=8 already fails.

The separate question of ordinary log-concavity of the unshifted coefficients A_k is not answered here; it is proved in [Wave 59.2](../wave-59-2-nested-binomial-log-concavity/PROOF.md). We do not claim a characterization of log-concavity in all parameter regimes.

**Source wording and what stays open (verification campaign).** MO 468413 (CHUAKS, posted 2024-04-05, no answers) states, after the unshifted log-concavity question: "It seems further that if we let $`f_{t,d}(x)=\sum_{k=1}^{td} A_{t,d,k}x^{td-k}`$ then for $`t`$ even $`f_{t,d}(x)`$ are real rooted. In all cases, $`h_{t,d}(x):=f_{t,d}(x-1)`$ is always log-concave and palimdormic", with the example $`h_{2,4}(x)=15x^4+75x^3+15x^2`$ (so "palindromic" means after removing the initial power of $`x`$, as above). The three bullets answer these assertions as universal claims. They leave open: real-rootedness of $`f_{2,d}`$ for $`t=2`$ (degree-1 at $`d=2`$; an exact root count finds all roots real for $`3\le d\le 11`$); log-concavity of $`h_{t,d}`$ for even $`t`$ (no failure for $`t=2,\ d\le 11`$ or $`t\in\{4,6\},\ d\le 7`$); log-concavity of $`h_{t,d}`$ for odd $`t\ge3`$ and small $`d`$ below the threshold of Section 3; and the higher-level nested binomials mentioned at the end of the post. These numerical remarks are from the campaign review, not part of the proof.

## 1. Polynomial reciprocity and classification of palindromicity

Let `G(z)=Σ_{n≥0}p(n)z^n=B(z)/(1−z)^{N+1}`. The binomial basis gives

```math
G(z)=(1-z)^{-1} \sum_k A_k (z/(1-z))^k, \\
h(x)=x^N B(1/x).
```

One also has `G(1/z)=−Σ_{n≥1}p(−n)z^n`, expanded at z=0. This can be checked term by term in the basis binom(n,k): its initial generating function `z^k/(1−z)^{k+1}` becomes `(−1)^{k+1} z/(1−z)^{k+1}`, and `binom(−n,k)=(−1)^k binom(n+k−1,k)`.

Let ν be the first n≥0 with `binom(n,t)≥d`, so B starts in degree ν. If t is even, p(−n)=p(n+t−1) as polynomial functions of n, and p has zeros at 0 through t−1. Therefore `G(1/z)=−z^{1-t}G(z)` and, since N is even, `B(z)=z^{N+t}B(1/z)`. This gives the palindromic nonzero part of B and hence of h. If t=1 or d=1, p is a single binomial basis term and f=h=1.

For odd t≥3, `(−1)^N p(−n)=binom(binom(n+t−1,t)+d−1,d)`, which equals 1 at n=1. From reciprocity,

```math
h(z)=(1-z)^{N+1} \sum_{n \ge 1} (-1)^N p(-n)z^{n-1}.
```

So h has constant term one and B has actual degree N. If either polynomial has a palindromic nonzero part, then `B(z)=z^{N+ν}B(1/z)`. Substituting into G and comparing coefficients gives the polynomial identity `p(n)=(−1)^N p(ν−1−n)`. A degree-N polynomial of leading coefficient c invariant under signed reflection across a/2 must have coefficient of degree N−1 equal to `−cNa/2`, by expansion. Here `p(n)=binom(n,t)^d/d!+O(n^{N-t})` as a polynomial, so its coefficient of degree N−1 is `−cN(t−1)/2`. Thus ν=t. For d≥2 this is impossible because `binom(t,t)=1`.

## 2. All real roots on the two-edge slice

Two t-sets on k vertices with union all k have intersection size i=2t−k. For i≤t−1, choose the first edge, choose its i common vertices, and take all vertices outside the first edge for the rest of the second. Divide by two for the unordered edges. Thus

```math
2 f_{t,2}(x)= \sum_{i=0}^{t-1} \binom{2t-i}{t}\binom{t}{i}x^i \\
= x^t (P_t(1+2/x)-1)
```

where [P_t is the Legendre polynomial](https://dlmf.nist.gov/18.5), using its expansion about 1. f has nonzero constant coefficient, so analyse y=1+2/x. For y>1, the positive expansion about 1 gives P_t(y)>1. For −1<y<1, the [integral representation](https://dlmf.nist.gov/18.10) gives |P_t(y)|<1: the integrand `(y+i√(1−y²)cos θ)^t` has modulus less than one away from the integration endpoints. For y<−1 use P_t(−y)=(−1)^t P_t(y), so again P_t(y)≠1. y=1 is not reached for finite x. At y=−1, P_t(−1)=1 exactly when t is even, and this zero of P_t(y)−1 is simple since the derivative at 1 from the expansion is t(t+1)/2 and parity yields the derivative at −1. This gives one real root x=−1 for every even t, and none for odd t>1. For instance `f_{4,2}(x)=(x+1)(10x²+35x+35)`, where the quadratic discriminant is negative.

## 3. Shifted log-concavity fails in an infinite odd-t family

For odd t write `b_n=binom(binom(n+t−1,t)+d−1,d)`. The first three coefficients of h are

```math
h_0=1, \\
h_1=b_2-(td+1), \\
h_2=b_3-(td+1)b_2+\binom{td+1}{2}.
```

As polynomials in d, b_2 has degree t, while b_3 has degree `binom(t+2,2)−1=t(t+3)/2>2t` for t≥3. The leading coefficient of b_3 is positive. Consequently `h_0 h_2−h_1²` has positive leading coefficient and is positive for all sufficiently large d at every fixed odd t≥3. At t=3,d=8 the three coefficients are (1,140,20485); the gap is 885.

**Checks and novelty.** `python checks/nested-binomial-replay.py` obtains A by exact forward differences, checks the explicit counterexamples, checks the two-edge Legendre identity and compares the general h symmetry classification on a bounded grid. The formulas and reciprocity arguments prove the full stated scopes without computation. The source's hypergraph interpretation and the classical Legendre identities are prior. Searches of the question number, exact title, conjecture wording, related binomial transforms and public proof repositories did not reveal an existing treatment of these assertions. Novelty remains provisional.

## Prior work and what is new

The definitions, the covering interpretation of $`A_{t,d,k}`$ (number of sets of $`d`$ distinct $`t`$-subsets of $`[k]`$ with union $`[k]`$; comment by Nate on the question) and the three conjectural assertions are from MO 468413. For $`t=2`$ the rows of $`A_{2,d,k}`$ are OEIS [A054548](https://oeis.org/A054548) (labeled graphs without isolated vertices, by edges) and Govindarajan's triangle OEIS [A216805](https://oeis.org/A216805). The reciprocity $`\sum_{n\ge1}p(-n)z^n=-G(1/z)`$ for a polynomial $`p`$ and its consequence that symmetry of the numerator $`B`$ is equivalent to a reflection identity $`p(-n)=\pm p(n+c)`$ are classical (Popoviciu; Stanley, *Enumerative Combinatorics* Vol. 1, 2nd ed. 2012, Prop. 4.2.3). The Legendre facts used are the expansion $`P_t(y)=\sum_i\binom ti\binom{t+i}{i}\left(\frac{y-1}{2}\right)^i`$ ([DLMF 18.5](https://dlmf.nist.gov/18.5)), the Laplace integral ([DLMF 18.10](https://dlmf.nist.gov/18.10)) and the bound $`|P_t(y)|\le1`$ on $`[-1,1]`$ ([DLMF 18.14.1](https://dlmf.nist.gov/18.14.E1)), made strict inside by the Laplace integral as in Section 2. What this writeup adds is the application of these tools to the three assertions: the exact classification of when $`h_{t,d}`$ is palindromic, the identification $`2f_{t,2}(x)=x^t(P_t(1+2/x)-1)`$ giving the real-root count on the slice $`d=2`$, and the degree comparison in $`d`$ refuting shifted log-concavity for every odd $`t\ge3`$. The concrete instances $`(t,d)=(3,8)`$ and $`f_{4,2}`$ are credited to earlier open-math-agents Lean work (header); that repository could not be opened during the campaign review. The verification campaign (2026-12) found no earlier treatment of these assertions.

## Reproducibility

The proof uses no computation (`computation_role: SANITY-ONLY`). The concrete counterexamples, $`h_{3,8}`$ (non-palindromic, first log-concavity inequality fails) and the non-real root of $`f_{4,2}`$, are checked in Lean (`formalization/KiwiLean/Wave57_5.lean`); the classification, the Legendre identity for all $`t`$ and the infinite families are not. Replay from the repository root (Python 3 with `sympy`, about 0.5 s):

```
python3 results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/checks/nested-binomial-replay.py
```

Expected output: `156 exact symmetry grid checks, 11 two-edge identities, and explicit log-concavity witness passed.` (palindromicity classification for $`1\le t\le12,\ 1\le d\le13`$; the Legendre identity for $`2\le t\le12`$; the $`(3,8)`$ witness).
