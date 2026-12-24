> **ID:** `Wave 9.1` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [Gessel, ECA 2022 S3I8, question 1](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** The identity is de Bruijn's (*Asymptotic Methods in Analysis*, p. 71), quoted by Gessel; the contribution is the requested purely formal proof (formal Gaussian moments plus a unit-shift uniqueness argument). The same proof route is outlined in a public task description of 1 Dec 2026 and written out in a later Zenodo record (see Prior work).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-9-1.md)

---

# A formal-power-series proof of de Bruijn's Stirling coefficient identity

**Wave 9 #1, complete proof draft, not externally reviewed.** The identity is classical; the target is Gessel's request for a proof using formal power series only. See [T. Mansour, Interview with Ira Gessel, *Enumerative Combinatorics and Applications* 2:2 (2022), Interview #S3I8, p. 3, problem (1)](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S3I8.pdf#page=3) and [Gessel's slides *Problems in Enumerative Combinatorics*, "A Bernoulli number identity", pp. 62–64](https://people.brandeis.edu/~gessel/homepage/slides/Enum%20comb%20probs%20slides.pdf#page=62).

**Statement (the source's question).** Gessel (interview, problem (1)): let $`\sum_{n\ge1} v_n x^n/n!`$ be the compositional inverse of $`\sqrt{2x-2\log(1+x)}`$ and $`B(x)=\sum_{k\ge2}B_k x^{k-1}/(k(k-1))`$; "by computing the asymptotic expansion for the gamma function in two different ways, de Bruijn showed that $`\sum_{k\ge0}2^{-k}v_{2k+1}x^k/k!=e^{B(x)}`$. Is there a formal power series proof?" Conventions below: the square root is the branch with linear coefficient $`+1`$; $`B_k`$ are defined by $`u/(e^u-1)=\sum B_k u^k/k!`$ (the sum defining $`B(x)`$ starts at $`k=2`$, so the sign of $`B_1`$ is irrelevant). **Theorem.** The displayed identity holds in $`\mathbb{Q}[[x]]`$, and the proof below uses only operations on formal power series over $`\mathbb{Q}`$ (a linear functional on polynomials, substitution, formal exp/log, formal differentiation, and coefficientwise polynomial identities in an auxiliary parameter). (An earlier version of this file cited Gessel's paper *On Miki's identity for Bernoulli numbers*, eq. (12), as a source; that paper does not contain this identity.)

Let u(z) be the unique formal series with linear coefficient 1 satisfying u(z)^2=2(z−log(1+z)); write its compositional inverse as v(y)=Σ v_j y^j/j!. Put B(x)=Σ_{j≥2} B_j x^(j−1)/(j(j−1)), with Bernoulli numbers from u/(e^u−1). The claim is

```math
\sum_{k \ge 0} 2^{-k} v_{2k+1} x^k/k! = \exp B(x).
```

All operations below are formal over the rationals. No integral, limit, or gamma asymptotic is used.

## 1. Polynomial moments and change of variables

Define E on Q[z] by E[z^(2k)]=(2k−1)!!, including E[1]=1, and E[z^(2k+1)]=0. Extend it coefficientwise to Q[z][[t]]. The defining recurrence gives E[(∂_z−z)F]=0. For h=z+O(t) in Q[z][[t]], the following formal change of variable holds:

```math
E[F(h) \partial _z h \exp((z^2-h^2)/2)] = E[F(z)].
```

Indeed, interpolate with h_s=z+s(h−z). Differentiating the expression inside E in s gives (∂_z−z) applied to (∂_s h_s) F(h_s) exp((z²−h_s²)/2), by the product/chain rules. Each coefficient of t is polynomial in s and z, so the expression after E is constant in s; compare s=1 and s=0. This proves covariance without appealing to a real Gaussian measure.

## 2. Identify the series and derive its shift

Set

```math
F_t(z) = \exp((\log(1+tz)-tz)/t^2 + z^2/2), \qquad I(t) = E[F_t(z)].
```

The exponent is O(t) in Q[z][[t]]. Apply covariance with h=v(tz)/t=z+O(t). Then u(th)=tz; (log(1+th)−th)/t²=−z²/2. The integrand in covariance reduces to v'(tz). Accordingly

```math
I(t)=E[v'(tz)] = \sum_{k \ge 0} v_{2k+1} t^{2k}/(2^k k!).
```

Here (2k−1)!!/(2k)!=1/(2^k k!). In particular I(t)=J(t²) with J(0)=1.

First, the logarithmic derivative of F_t is z−z/(1+tz), so applying E[(∂_z−z)((1+tz)F_t)]=0 gives E[zF_t]=t I(t). Thus E[(1+tz)F_t]=(1+t²)I(t).

Now apply covariance to this weighted expectation, with h=t+sqrt(1+t²)z and t_+=t/sqrt(1+t²). Then 1+th=(1+t²)(1+t_+z), and h/t=1+z/t_+. The factor 1+th raises the coefficient of log(1+t_+z) in the exponent from 1/t² to 1/t²+1=1/t_+². The derivative of h contributes sqrt(1+t²). Hence

```math
E[(1+tz)F_t] = \exp((1/t^2+3/2)\log(1+t^2)-1) I(t_+).
```

The exponent has zero constant term. Dividing by 1+t² and taking formal logarithms yields, for x=t²,

```math
\log J(x)-\log J(x/(1+x))=(1/x+1/2)\log(1+x)-1. \qquad (*)
```

## 3. The Bernoulli series satisfies the same shift

Write n=x^(−1) as formal notation and b(n)=B(1/n). Its second derivative in n is Σ_{j≥2} B_j n^(−j−1). Define the purely formal map Λ by Λ[u^j]=j! n^(−j−1); applying the binomial theorem gives $`\Lambda[e^{-u}f](n)=\Lambda[f](n+1)`$, coefficientwise. The Bernoulli generating function therefore gives

```math
\begin{aligned} \bigl(b(n)-b(n+1)\bigr)'' &= \Lambda\bigl[(1-e^{-u})(u/(e^u-1)-1+u/2)\bigr]\\ &= \Lambda\bigl[(u/2)(1+e^{-u})-(1-e^{-u})\bigr]\\ &= \tfrac{1}{2}\bigl(n^{-2}+(n+1)^{-2}\bigr) - \bigl(n^{-1}-(n+1)^{-1}\bigr). \end{aligned}
```

This is exactly the second derivative of (n+1/2)log(1+1/n)−1. Both undifferentiated series have zero terms in n^0 and all positive powers, so the second derivative is injective on their space and they coincide. Thus B satisfies (*). Finally if two solutions of (*) with constant term zero differ first at a x^k, k≥1, the difference of the two left-hand sides begins at k a x^(k+1); it cannot be zero. Therefore log J=B, proving the claimed identity.

## Prior work and what is new

- **The identity** is not new: it is de Bruijn's, *Asymptotic Methods in Analysis* (North-Holland 1958; Dover 1981), p. 71 (location given by Gessel, [MathOverflow answer 471184](https://mathoverflow.net/a/471184), May 2024), obtained by expanding $`\Gamma`$ asymptotically in two ways. Lagrange-inversion formulas for the coefficients $`v_{2k+1}`$ as Stirling coefficients are in Brassesco–Méndez, *The asymptotic expansion for the factorial and Lagrange inversion formula*, [arXiv:1002.3894](https://arxiv.org/abs/1002.3894), and Paris, [arXiv:1405.3423](https://arxiv.org/abs/1405.3423); in both the identification with the Bernoulli exponential goes through the analytic Stirling expansion.
- **Ingredients that are standard:** the Gaussian moment functional $`E`$ with $`E[(\partial_z-z)F]=0`$ (Wick/Stein identity); the fact that the Stirling–Bernoulli series solves the unit-shift equation coming from $`\Gamma(n+1)=n\Gamma(n)`$ (§3 is a formal version of this classical computation); uniqueness of normalised solutions of the shift equation.
- **What this writeup adds:** a proof of de Bruijn's identity entirely inside $`\mathbb{Q}[z][[t]]`$, answering Gessel's question: the formal change of variables of §1, the identification $`I=J(t^2)`$ via the inverse root, and the exact affine substitution of §2 giving the shift equation $`(*)`$ for the inverse-series side without any asymptotics.
- **Same proof route elsewhere.** A public research-task description, [the-omega-institute/trureturing issue #37958](https://github.com/the-omega-institute/trureturing/issues/37958) (opened 1 Dec 2026), outlines the same route (Gaussian moment functional, change-of-variable rule, inverse-root substitution, affine shift $`t\mapsto t/(1+t)`$, Bernoulli shift, uniqueness) and reports unpublished Lean declarations; it contains no written proof. A full write-up of the same proof is in Z. He, *A purely formal proof of de Bruijn's Bernoulli identity for inverse series*, Zenodo [10.5281/zenodo.25029518](https://doi.org/10.5281/zenodo.25029518), a later record (created 10 Dec 2026, 23:13 UTC, after this collection's public release; single version).
- No earlier formal-power-series proof was found (searches recorded in the [review report](../../review/reports/wave-9-1.md)).

## Reproducibility

The proof uses no computation. A sanity check, [`checks/check_de_bruijn_identity.py`](checks/check_de_bruijn_identity.py) (exact rational arithmetic, standard library plus `sympy.bernoulli`), computes the inverse series and verifies both the identity and the shift equation $`(*)`$ through $`x^{13}`$:

```
python3 checks/check_de_bruijn_identity.py
```

Expected output (under one second): two lines ending in `True`, and the coefficients `1, 1/12, 1/288, -139/51840, -571/2488320, …` (the Stirling coefficients). Role: SANITY-ONLY.
