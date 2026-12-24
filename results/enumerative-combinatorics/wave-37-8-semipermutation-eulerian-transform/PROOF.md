> **ID:** `Wave 37.8` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [MathOverflow 489302](https://mathoverflow.net/q/489302)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/semipermutation_eulerian_transform.py`](checks/semipermutation_eulerian_transform.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Lin (EJC 31(3) P3.17, 2024; Betti-number interpretation), Chow (MO 489302, Mar 2025), Alekseyev (first-entry coefficient formula, via Conger 2005), Fertig–Miller (adjacent-length recurrence, OEIS A381706) and Gaiffi–Interdonato (arXiv 2601.17945v2, 27 Sep 2026), whose Remark 5.15, eqs. (5.18)–(5.19), already contains formula (1) in coefficient form. Retained scope: the joint EGF (2), the fixed-k OGF (3) as a summation of the known first-entry refinement, the variance obstruction for k >= 2 and the defect-2/3 real-rootedness classification.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-37-8.md)

---

# A generating function and root obstructions for semipermutation Eulerian numbers

**Source and scope.** In [Chow's MathOverflow question MO489302](https://mathoverflow.net/questions/489302/a-new-generalization-of-eulerian-numbers) and particularly its comments, Sawin suggests a fixed-length rational generating function and a full generating function; Alexandersson asks about real-rootedness. Alekseyev already gives an exact first-rank binomial coefficient sum on that page. Sawin already notes non-real-rootedness when the chosen length is one. The new claims here are exact generating functions of both kinds, a uniform variance obstruction, and exact root classifications for two and three omitted entries. This does not classify roots for all numbers of omitted entries.

Let B(n,k;t) enumerate words of k distinct members of [n], with weight t raised to the count of adjacent descents plus the number of unchosen entries exceeding the first entry. This is the source's i−1 exponent convention. Let A_n(t) be the ordinary Eulerian polynomial with A_0(t)=1, and F(z)=sum A_n(t) z^n/n! = (1−t)/(exp((t−1)z)−t), with values at t=1 taken by continuity.

**Theorem.** For n≥k≥1 and L=n−k, with [j]_t=1+t+…+t^(j−1),

```math
\begin{aligned} B(n,k;t) &= A_n(t) - \sum_{r=2}^L \binom{n}{r} t\,[r-1]_t\, A_{n-r}(t), \qquad (1)\\ \sum_{L\ge 0,\,k\ge 1} B(L+k,k;t)\,\frac{x^L y^k}{(L+k)!} &= \frac{y\,e^x\bigl(F(x)-F(y)\bigr)}{(x-y)F(x)}. \qquad (2) \end{aligned}
```

In (2) the divided difference is a formal power series; set y=xu to mark chosen length u and total size x. If A_{k,j}(t) counts k-permutations with first entry j by adjacent descents, the ordinary fixed-k function is

```math
\sum_{n \ge k} B(n,k;t) x^n \\
= x^k \sum_{j=1}^k A_{k,j}(t) / ((1-x)^j (1-xt)^{k-j+1}). \qquad (3)
```

In particular its denominator divides the one in Sawin's comment.

**Integral proof of (1).** Give independent uniform [0,1] labels to a directed path of m=k−1 edges with L incoming leaf edges attached to its initial vertex. Label comparisons induce a uniform total order. Directed descents on the path produce the selected-word descents, and the incoming leaf comparisons give its missing-entry term; each chosen word is represented by L! total orders. Given root label u, each incoming leaf contributes the conditional factor f(u)=t+(1−t)u, and the path contributes g_m(u), where g_0=1 and

```math
g_{m+1}(u) = t \int_0^u g_m(v)dv + \int_u^1 g_m(v)dv.
```

Thus B(n,k;t)L!/n! = int_0^1 f(u)^L g_m(u)du =: P(L,m). The derivative g_{m+1}'=(t−1)g_m and the boundary g_{m+1}(1)=t g_{m+1}(0) imply, for L≥1,

```math
P(L,m) = L P(L-1,m+1) - t [L-1]_t g_{m+1}(0).
```

This follows by integrating the derivative of f^L g_{m+1}; take [0]_t=0. Here g_{m+1}(0) is A_{m+1}(t)/(m+1)!, since the first path edge from root label zero cannot be a descent. Substitution and iteration down to L=0 give (1).

For (2), the initial A_n term has series y(F(x)−F(y))/(x−y). The correction convolves it in x with C(x)=sum_{r≥2}t[r−1]_t x^r/r! and 1−C(x)=(exp(tx)−t exp(x))/(1−t)=exp(x)/F(x). For (3), condition on j, the relative rank of the first chosen entry, with a unchosen lower entries and b unchosen higher entries. Insert the a lower entries in the j rank gaps below the first, and the b higher entries in the k−j+1 gaps above it. They give binom(a+j−1,j−1) binom(b+k−j,k−j) choices, contributing x^(a+b)t^b. Two binomial series yield (3). Formula (3) sums the known first-rank refinement in a new parameter, not a claim that the refinement is new.

## Root consequences

The distribution for a uniform chosen word has variance

```math
\mathrm{Var} = \frac{n + 1 + L(L-1)}{12}\qquad (k\ge 2).
```

Indeed each of the n−1 edge indicators has variance 1/4. Disjoint edges are independent; indicator pairs oriented the same way at a common vertex have covariance +1/12 and those with opposite orientations have −1/12, by considering the six orders of their three labels. There are binom(L,2) positive pairs and L+k−2 negative pairs. If all roots are real, positivity forces every root negative and the normalized polynomial is a product of n−1 Bernoulli generating factors. Its variance is at most (n−1)/4. Thus **B is not real-rooted when L(L−1)>2n−4** for k≥2, proving Sawin's fixed-k suspicion for all sufficiently large n relative to k. The all-ones k=1 case was already noted.

**Exact small-defect classification.** When L=2 the polynomial is real-rooted precisely for n=4,6,8. When L=3 it is never real-rooted. For L=0 or 1 these are the ordinary Eulerian polynomials, as (1) also shows.

Here is the proof for defects 2 and 3. The involution complementing labels makes B reciprocal of degree d=n−1. A reciprocal real-rooted polynomial with positive coefficients has nonnegative coefficients in the basis t^j(1+t)^(d−2j): reciprocal negative roots pair into positive multiples of (1+t)^2+ct with c≥0, and any unpaired roots are −1. Therefore a negative top coefficient in this basis excludes real-rootedness. It is (-1)^(d/2) B(-1) for even d, and (-1)^((d−1)/2) B'(-1) for odd d.

Let E_j for j odd be the positive tangent numbers, tan(z)=sum E_j z^j/j!. From F(z)|_{t=−1}=1+tanh z,

```math
A_j(-1) = (-1)^{(j-1)/2} E_j \qquad (j\text{ odd}).
```

The even-in-z part of the t-derivative of F at t=−1 is tanh²(z)/2. Hence for positive even j,

```math
A'_j(-1) = (-1)^{j/2+1} E_{j+1}/2.
```

For L=2 formula (1) now gives for the top coefficient

```math
\begin{cases} E_n - \binom{n}{2} E_{n-2}, & n\text{ odd};\\ \frac{1}{2}\bigl(E_{n+1} - \binom{n}{2} E_{n-1}\bigr), & n\text{ even}. \end{cases}
```

The tangent expansion E_j/j! = 2(2/π)^(j+1) sum_{h≥0}(2h+1)^(−j−1) follows by logarithmic differentiation of the cosine product. Thus consecutive odd ratios of the normalized E_j are strictly below 4/π². In odd n≥3 the required ratio has sign bound E_n/(binom(n,2) E_(n−2)) < 8/π² < 1. In even n≥10 the analogous ratio is < (8/π²)(n+1)/(n−1) ≤ 88/(9π²) < 1. For n=4,6,8 the gamma polynomials in the variable w=t/(1+t)^2 are respectively

```math
1+2w, \qquad 1+37w+16w^2, \qquad 1+212w+1616w^2+160w^3.
```

The quadratic has two negative roots by sign, product, and discriminant; the cubic alternates signs at −10, −9, −1/10, and 0, so has three negative roots. Every negative w-root gives two negative t-roots by solving w=t/(1+t)^2, and the remaining root is −1. This proves sharpness.

For L=3 the extra term in (1) is −binom(n,3)t(1+t)A_{n−3}. It vanishes at −1 and hence leaves the odd-n obstruction unchanged, while in even n it decreases the top coefficient by binom(n,3)E_(n−3). At n=4,6,8 the resulting coefficients are respectively −2, −24, −736. This proves the claimed all-n defect-three exclusion.

## Prior art

[MO489302](https://mathoverflow.net/questions/489302/a-new-generalization-of-eulerian-numbers), [OEIS A381706](https://oeis.org/A381706), and [Gaiffi–Interdonato v2](https://arxiv.org/abs/2601.17945) are primary or maintainer sources for the counts, refined formula, existing recurrence, and permutation bijections. The finite derivative and variance proofs above are not conclusions of those cited formula/bijection statements; no matching generating function or root classification surfaced in the source, exact-title, repository and previous-wave checks. The fixed-k nonreal conclusion was conjectured by Sawin; its k=1 example is prior. No priority guarantee is implied.

Equation (1) is the telescope of the adjacent-length recurrence, which is already present in the Fertig–Miller discussion up to its indexing. The integral supplies a proof and a clear normalization; (1) is not counted independently.

**Prior work and what is new (verification campaign, 2026-12).** Formula (1) is already in the literature in coefficient form: Gaiffi–Interdonato, [arXiv 2601.17945v2](https://arxiv.org/abs/2601.17945v2) (v2 of 27 Sep 2026; not in v1 of 25 Jan 2026), Remark 5.15, eqs. (5.18)–(5.19), give the number of selections of k+1 entries of [n] with i descents as a sum over d ≤ k of binomial(n,d) times Eulerian numbers of size d shifted by 1,…,n−d−1. In polynomial form, with this file's selected length k, that is $`B(n,k;t)-1=\sum_{j=0}^{k-1}\binom{n}{j}\,t\,[n-j-1]_t\,A_j(t)`$, which is (1) after subtracting the classical recurrence $`A_n(t)-1=\sum_{j=0}^{n-2}\binom{n}{j}\,t\,[n-j-1]_t\,A_j(t)`$. The Betti-number interpretation is Lin's (Electron. J. Combin. 31(3) (2024) #P3.17, Proposition 4.2); the first-entry refinement used in (3) is Conger's ([arXiv math/0508112](https://arxiv.org/abs/math/0508112)), as used in Alekseyev's answer on MO 489302; the denominator shape of (3) is Sawin's comment there. Formula (1) also yields Sawin's fixed-k conclusion directly for n ≥ 2k+1: the coefficients of $`t^i`$ for k−1 ≤ i ≤ n−k are all equal and positive, which Newton's inequalities forbid for a real-rooted polynomial; this observation is made in a later record (Z. He, [Zenodo 10.5281/zenodo.25058577](https://doi.org/10.5281/zenodo.25058577), created 2026-12-10 15:21 UTC, after this collection's public release), which also proves the same variance identity and the variance obstruction including the equality case L(L−1) = 2n−4. What this file adds beyond the pre-December literature: the integral proof of (1), the joint exponential generating function (2), the summed fixed-k OGF (3), the variance identity and obstruction L(L−1) > 2n−4, and the exact real-rootedness classification for L = 2 (only n = 4, 6, 8) and L = 3 (never). No earlier source for these was found (searches listed in the review report); this is a negative search result.

## Reproducibility

`python3 checks/semipermutation_eulerian_transform.py` (standard library only; about 0.5 s) checks (1) against brute force for n ≤ 8 and against the first-entry convolution for n ≤ 32, the variance formula, the EGF coefficient identity at four values of t, and the defect-2/3 gamma signs for n ≤ 33. Expected output: `528 pairs through n=32 checked; brute force through n=8; all defect signs through n=33`. Computation role: MIXED — the three gamma polynomials for L = 2 and the three coefficients −2, −24, −736 for L = 3 are small finite computations the classification uses (each also checkable by hand); everything else is sanity checking of proved identities. The [Lean A381888 proof](https://lefttosolve.com/p/oeis-a381888) concerns sums across chosen length, not these fixed-length/root conclusions.
