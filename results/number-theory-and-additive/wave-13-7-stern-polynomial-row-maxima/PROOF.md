> **ID:** `Wave 13.7` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2011
> **Target / Source:** [Ulas, On Certain Arithmetic Properties of Stern Polynomials](https://publi.math.unideb.hu/paper/1586/download/)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_stern_maxima.py`](checks/replay_stern_maxima.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Ulas’s t>2 maximum (and the classical t=1 Fibonacci case) and Klavžar–Milutinović–Petr’s hyperbinary interpretation; retained scope is the maximum for 0<t<2 and exact maximizers.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-13-7.md)

---

# Exact dyadic row maxima of Stern polynomials at every positive real argument

**Original question.** [Ulas, On Certain Arithmetic Properties of Stern Polynomials (2011), immediately before Theorem 2.7](https://publi.math.unideb.hu/paper/1586/download/), asks for the maximum and minimum of B_j(t) on 2^(n−1)≤j≤2^n at positive real t ("for given positive real number a we ask what is the maximum (minimum) of B_i(a) for i ∈ [2^(n−1), 2^n]"). The source proves the maximum t^n for t>2 (Thm. 2.7(1)) and the minimum for 0<t≤2 (Thm. 2.7(2)); t=1 is classical. Our draft answers exactly the remaining maximum for 0<t≤2 (t=2 being immediate); the minimum for t>2 is not treated here. The probability interpretation also gives an exact closed-form exponent, for symmetric three-consecutive-digit laws only, for the more general question [Feldheim–Sen §7(1), 2016](https://arxiv.org/pdf/1603.03811). Count as one original RESULT slot (Stern maxima), not two. Literature check not priority certification.

### Theorem, with computable extremizer at every length

Here B_0=0, B_1=1, B_(2i)=tB_i, B_(2i+1)=B_i+B_(i+1) are the Stern polynomials of Klavžar–Milutinović–Petr, t>0 is real, and the requested maximum is M_n(t)=max{B_j(t): 2^(n−1)≤j≤2^n} for n≥1 (M_0=B_1=1).

Put x_0=1,y_0=0 and iterate

```math
(x_{j+1},y_{j+1})=(\max\{x_j+y_j,t x_j\},\min\{x_j+y_j,t x_j\}).
```

Then the requested maximum is x_n. The pair (x_n,y_n) is the sorted list of two adjacent values in the requested dyadic interval; an index attaining x_n is reconstructed by descending to the left child pair when its left element is the larger and to the right child pair otherwise.

There is also a closed form using at most one regime change. For t≥2, x_n=t^n. For 0<t<2 put

```math
L=0\ \ (0<t\le1),\qquad
L=\left\lceil\frac{-\log(t(2-t))}{\log t}\right\rceil\ \ (1<t<2).
```

For 0≤n≤L, x_n=t^n, and for j≥0

```math
\binom{x_{L+j}}{y_{L+j}}
=
\begin{pmatrix}1&1\\t&0\end{pmatrix}^{j}
\binom{x_L}{y_L},\qquad
(x_L,y_L)=
\begin{cases}(1,0)&L=0,\\(t^L,(t^L-1)/(t-1))&L>0.
\end{cases}
```

In particular x_n is a linear combination of ((1±sqrt(1+4t))/2)^n in its eventual regime, with a positive coefficient for the larger root; x_n^(1/n)→max(t,(1+sqrt(1+4t))/2).

### Proof of exact optimality at every step

By definition B_0=0, B_1=1, B_(2i)=tB_i and B_(2i+1)=B_i+B_(i+1). The interval [2^r,2^(r+1)] subdivides each adjacent pair (u,v) into (tu,u+v),(u+v,tv). If the parent sorted pair is (x,y) with x≥y, its greatest child in sorted componentwise order is the child retaining tx: both children share x+y, and sorting two coordinates is monotone in either. The greatest-child map G(x,y)=sort_desc(x+y,tx) is itself componentwise monotone. Inductively, there is a *single realizable adjacent pair* which after sorting dominates all other sorted pairs of its row, and it is obtained by repeatedly descending to the greatest child. For row n=1 the pair is (1,t), whose sorted value is G(1,0). This proves the claimed exact recurrence, including the maximizing descent rule and all ties.

For t≤1 one always has x+y≥tx. For t≥2, x+y≤2x≤tx on the entire sorted cone, making x_n=t^n. For 1<t<2, while y/x<t−1, the ratio updates u→(1+u)/t and x_n=t^n, giving u_n=(1−t^(−n))/(t−1). It first reaches t−1 when n=L. Once y/x≥t−1, the new ratio t/(1+u)≥t/2≥t−1 and stays in the linear branch. This proves the switch formula. The two eigenvalues have distinct moduli for every t>0; the positive left Perron vector pairs positively with (x_L,y_L), giving the limit.

### Probabilistic corollary (separate broader question; only a slice in closed form)

For independent digits supported on {0,1,2} with law (a,b,a), a>0, 2a+b=1, put t=b/a. The coefficients of the product ∏_{i=0}^{n−1}(1+t z^(2^i)+z^(2^(i+1))) enumerate the unnormalized distribution. Parity of the first digit gives h_n(2j)=h_(n−1)(j)+h_(n−1)(j−1) and h_n(2j+1)=t h_(n−1)(j). Hence h_n(j)=B_(j+1)(t) for 0≤j≤2^n−1 by induction; symmetry covers the rest. The maximum over that whole interval is the newest dyadic row's maximum, because x_n is nondecreasing (x+y≥x and the max also contains that term). Thus p_n=a^n x_n exactly, and the maximum atom has decay exponent

```math
\lambda=-\log\max\left(b,\ (a+\sqrt{a^2+4ab})/2\right).
```

The case b=0 follows directly by binary uniqueness and a=0 by determinism. Translation and integer rescaling of the three support points preserve p_n.

For general bounded integer digit support of width w≥1, the same exponent is effectively computable even without this symmetry. For sums of n+m independent weighted digits, split into X+2^n Y. Conditional terms for a fixed atom can involve at most w possible integer Y, since X has support in an interval of length w(2^n−1). Thus $`p_np_m\le p_{n+m}\le w p_np_m`$, whence

```math
-\frac{\log(w p_n)}n\le\lambda\le-\frac{\log p_n}n .
```

An exact finite convolution gets p_n for rational weights, and the certified error width is log(w)/n. This is not a general closed-form formula. Do not treat it alone as a full solution of Feldheim–Sen's question.

### Prior work and what is new

Ulas Thm. 2.7 states the strict t>2 result and the minimum formulas for 0<t≤2; its maximum proof does not cover 0<t<2. The endpoint t=2 is immediate from the identity B_i(2)=i or continuity, and is not new. Results on zeros do not give the maxima: the conjecture of Dilcher et al. that all zeros lie in Re(t)<1 (partial progress: no zeros in |t−2|≤1) and the Ulas–Ulas prime-index irreducibility conjecture (proved) are in [Altizio 2025, arXiv:2511.03847](https://arxiv.org/abs/2511.03847). The usual Stern golden-ratio/Fibonacci row maxima correspond to t=1 (observed by Lucas, as recalled with Lansing's refinements in [R. Paulin, arXiv:1608.08322](https://arxiv.org/abs/1608.08322)). The identification of B_(j+1)(t) as the generating polynomial of hyperbinary representations of j by number of digits 1 is [Klavžar–Milutinović–Petr, *Adv. Appl. Math.* 39 (2007) 86–95, Thm. 2](https://doi.org/10.1016/j.aam.2006.01.003), and the child-pair representation is classical. In the probabilistic corollary, the lower bound p_(n+m)≥p_np_m and the existence of λ are Feldheim–Sen's own remark in §7(1); the upper bound p_(n+m)≤w p_np_m and the closed form for laws (a,b,a) are added here; the candidate contribution is sorted simultaneous dominance resolving the full positive-real envelope, including its initial nonlinear regime and maximizing descent. Exact-title, extremal-term and concentration searches (repeated in the verification campaign: arXiv, zbMATH titles containing "Stern polynomials" through 2026) found no matching general formula for 0<t<2.

### Reproducibility

Computation role: **SANITY-ONLY** (the proof uses no computation). From the repository root:

```
python3 results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/checks/replay_stern_maxima.py
```

Standard library only, exact rational arithmetic. For 133 rational t (all a/b with 1≤a,b≤14 plus values near 8/5 and 2) and rows n=1..11 it compares the full Stern row with the greedy recurrence and the descent index, and checks that every adjacent pair is dominated; for five t values and n≤8 it compares x_n with brute-force weighted {0,1,2}-digit sums. Expected output: `1463 exact row checks, 272251 adjacent domination checks, 40 direct digit-law comparisons passed`; runtime about 1–4 s.
