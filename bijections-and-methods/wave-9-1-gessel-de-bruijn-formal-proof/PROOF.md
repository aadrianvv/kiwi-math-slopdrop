> **ID:** `Wave 9.1` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [Gessel, ECA 2022 S3I8, question 1](https://people.brandeis.edu/~gessel/homepage/papers/miki2.pdf#page=6)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Identity is classical (Gessel); retained contribution is the requested formal Gaussian-coefficient proof.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A formal-power-series proof of de Bruijn's Stirling coefficient identity

**Wave 9 #1, complete proof draft, not externally reviewed.** The identity is classical; the target is Gessel's request for a proof using formal power series only. See [Gessel, On Miki's identity, equation (12)](https://people.brandeis.edu/~gessel/homepage/papers/miki2.pdf#page=6) and [Gessel's problem slides](https://people.brandeis.edu/~gessel/homepage/slides/Enum%20comb%20probs%20slides.pdf#page=63).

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

**Scope and prior work.** This is a proof of the requested formal identity, not a new identity, new asymptotic expansion, or claim of priority. The polynomial-moment functional is standard. Exact-phrase searches and Gessel's published question were consulted; priority of this particular algebraic proof still needs cross-checking against more recent formal and saddle-point literature.
