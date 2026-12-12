> **ID:** `Wave 28.6` · **Category:** Self-Posed Follow-Up
> **Field:** Analysis, probability and optimization · **Source Year:** —
> **Target / Source:** Self-posed
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Asymmetric exponent with odd 0 < a < m, 0 < b < n and globally nonnegative H with H(+-1) > 0 only (Stengle 1996 and Henrion’s exact Stengle relaxations credited; for d = 1 the upper bound is a special case of Henrion–Safey El Din 2026, Thm 1).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-28-6.md)

---

# Sharp convergence exponents for asymmetric Stengle interval problems

**Self-posed exact follow-up.** The classical Stengle interval problem has exact finite relaxation values, already proved by [Didier Henrion (2025)](https://arxiv.org/abs/2512.19141). We do not claim that result. Here we treat arbitrary unequal odd boundary multiplicities in the constraint and objective, proving the exact algebraic convergence exponent.

Let $`a,b,m,n`$ be odd positive integers with $`a<m`$ and $`b<n`$, and let $`H`$ be a globally nonnegative polynomial with $`H(1),H(-1)>0`$. Consider

```math
f=(1-x)^a(1+x)^b H(x),\qquad
g=(1-x)^m(1+x)^n,\qquad K=\{g\ge0\}=[-1,1].
```

The optimum is zero. Let $`e_R`$ be the infimum of $`\varepsilon`$ such that $`f+\varepsilon=s_0+g s_1`$ for sums of squares $`s_0,s_1`$ with both terms of degree at most $`2R`$.

**Theorem.** With $`d=\min(a,b)`$, $`e_R=\Theta(R^{-2d})`$, with constants depending on the fixed data only. The corresponding moment relaxation has the same value for all sufficiently large orders, by strict feasibility on the primal side. In particular replacing the symmetric cubic interval constraint by any higher odd power preserves the exponent 2 when the objective has simple endpoint zeros, but higher objective vanishing changes the sharp rate.

## Upper bound

Fix any positive even $`k\ge\max(m-a,n-b)`$, and let $`A=a-m+k,\ B=b-n+k`$, both nonnegative and even. Use the Chebyshev polynomial $`U_{N-1}`$ of the second kind. The polynomial

```math
s_1=H(x)(1-x)^A(1+x)^B U_{N-1}(x)^{2k}
```

is globally nonnegative and hence a sum of squares in one variable; the same fact will be used for $`s_0`$. Its key identity, setting $`t=1-x^2`$, is $`g s_1=f[tU_{N-1}(x)^2]^k`$.

On $`[-1,1]`$, writing $`x=\cos\theta`$ shows $`0\le tU_{N-1}^2\le1`$, so $`f-g s_1\ge0`$. Outside $`[-1,1]`$ write $`|x|=\cosh u`$, $`u>0`$. Then $`tU_{N-1}^2=-\sinh^2(Nu)`$. Because $`k`$ is even and $`f`$ is nonpositive on either exterior side, the difference can be negative only if $`u<\mathrm{arsinh}(1)/N`$. This forces $`||x|-1|=O(N^{-2})`$. In this region $`|f|=O(N^{-2a})`$ on the right and $`O(N^{-2b})`$ on the left (the opposite endpoint factor and $`H`$ are bounded there). Therefore a uniform additive $`C N^{-2d}`$ makes $`s_0=f+C N^{-2d}-g s_1`$ globally nonnegative. Both degrees are $`O(N)`$, since the extra powers are fixed. Choose $`N`$ proportional to $`R`$ with small enough coefficient to respect $`2R`$, giving the upper rate.

## Lower bound

Assume without loss of generality $`a\le b`$, and take $`\delta=(R+1)^{-2}`$. On $`[-1+\delta,1-\delta]`$, nonnegativity of $`s_0`$ gives $`0\le s_1\le(f+\varepsilon)/g`$. If $`\varepsilon\le\delta^a`$, then on the **right half** $`[0,1-\delta]`$, where $`1+x`$ is bounded above and below by constants,

```math
0\le s_1(x)\le C\bigl((1-x)^{a-m}+\varepsilon(1-x)^{-m}\bigr)
\le C'\delta^{a-m}.
```

It is important to use only this half interval so that the different vanishing order at the other endpoint does not worsen the bound. A real polynomial of degree at most $`2R`$ with supremum at most $`B_0`$ on $`[0,1-\delta]`$ has absolute value at most $`B_0 T_{2R}(2x/(1-\delta)-1)`$ for $`x\ge1-\delta`$, by the extremal property of Chebyshev. At $`x=1+\eta\delta`$, for any fixed $`0<\eta\le1`$, that Chebyshev factor is bounded uniformly in $`R,\eta`$: the argument is $`1+O(\delta)`$, and $`T_d(1+z)=\cosh(d\,\mathrm{arcosh}(1+z))`$. Thus $`s_1(1+\eta\delta)\le C''\delta^{a-m}`$.

At the same exterior point, $`f\le-c(\eta\delta)^a`$ and $`|g|\le C_g(\eta\delta)^m`$ for all large $`R`$, by $`H(1)>0`$. If $`\varepsilon\le(c/2)(\eta\delta)^a`$, nonnegativity of $`s_0=f+\varepsilon+|g|s_1`$ demands

```math
s_1(1+\eta\delta)\ge (c/(2C_g))\,\eta^{a-m}\delta^{a-m}.
```

Choose a fixed $`\eta>0`$ sufficiently small; $`a-m<0`$, so this contradicts the uniform exterior upper bound. Hence $`\varepsilon\ge c'\delta^a`$ for every feasible certificate (the alternative $`\varepsilon>\delta^a`$ is already enough). This gives the lower rate. Strict primal feasibility follows from integrating against a positive density on any compact subinterval of $`(-1,1)`$, yielding positive definite moment and localizing matrices in the truncated spaces; the SOS upper bound and Slater duality therefore give the same moment error.

**Prior-art boundary.** The ordinary Stengle exponent and its finite exact formula are known. The candidate contribution is the two-parameter/asymmetric objective and generator multiplicity law, with an elementary certificate using a sufficiently high *even* power of the sine/sinh factor and an endpoint-specific lower bound. No claim is made about exact finite coefficients for the generalized problems.

## Prior work and what is new

- **Stengle's example** ($`a=b=1`$, $`m=n=3`$, $`H=1`$): G. Stengle, "Complexity estimates for
  the Schmüdgen Positivstellensatz", J. Complexity 12 (1996) 167–174, gives a lower bound
  $`\Omega(1/r^2)`$ and an upper bound $`O((\log r)^2/r^2)`$ (as summarized in Henrion's paper;
  Stengle's paper itself was not accessible to the review). D. Henrion,
  [arXiv:2512.19141](https://arxiv.org/abs/2512.19141) (Dec 2025), proves the exact value
  $`-1/(r(r-2))`$ at relaxation order $`r\ge3`$.
- **The universal univariate upper rate**: D. Henrion and M. Safey El Din,
  [arXiv:2609.20544](https://arxiv.org/abs/2609.20544) (17 Sep 2026), Theorem 1, prove
  $`e_r=O(1/r^2)`$ for *every* univariate polynomial optimization problem on a bounded set, by a
  Chebyshev "odd-multiplicity desingularization" (their Lemma 5, built on
  $`(1-T_n(1-2t))/2`$) that is the same device as the factor $`tU_{N-1}^2=\sin^2(N\theta)`$
  used in the upper bound above. Hence the upper bound here is a special case of their theorem
  when $`d=1`$. Their Theorem 2 gives the exact error $`1/(2r(r-1))`$ for an asymmetric
  example (linear objective, constraint with one cubic endpoint zero), which is not of the form
  treated here (their objective is positive at the other endpoint).
- L. Baldi and M. Kočvara, [arXiv:2612.07255](https://arxiv.org/abs/2612.07255) (Dec 2026),
  confirm Stengle's rate numerically (their Problem 3) and do not treat other multiplicities.

What this writeup adds: for the two-endpoint family $`f=(1-x)^a(1+x)^bH`$,
$`g=(1-x)^m(1+x)^n`$ with odd $`a<m`$, $`b<n`$, the sharp exponent $`\Theta(R^{-2\min(a,b)})`$:
the matching lower bound for every such $`(a,b,m,n,H)`$ (generalizing Stengle's lower bound),
and the faster rate $`R^{-2d}`$ when both objective zeros have order $`d\ge3`$, which the
universal $`O(1/r^2)`$ bound does not see. The independence of the exponent from the constraint
multiplicities $`m,n`$ is consistent with Henrion–Safey El Din's remark that boundary
degeneracies affect only the constant. Searches of arXiv and Zenodo (queries in the review
report) found no earlier statement of the $`R^{-2d}`$ law.

## Reproducibility

The proof uses no computation and none is bundled.
