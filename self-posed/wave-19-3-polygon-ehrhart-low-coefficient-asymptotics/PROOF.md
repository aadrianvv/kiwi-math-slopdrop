> **ID:** `Wave 19.3` · **Category:** Self-Posed Follow-Up
> **Field:** Discrete geometry and tilings · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/2504.05123)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/screen_polygon_ehrhart.py`](checks/screen_polygon_ehrhart.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits trureturing 13-gon negative linear coefficient refutation of parent yes/no question; retained scope is the eventual fixed-coefficient sign pattern and constants.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Alternating asymptotics of every fixed positive-degree Ehrhart coefficient of polygon face orders

**Self-posed follow-up, not a new solution to the original question.** Lundström–Saud Maia Leite's [Question 6.5 in the current arXiv version](https://arxiv.org/abs/2504.05123) (journal Question 6.4) asks whether all coefficients are nonnegative. [Omega's public proof record](https://the-omega-institute.github.io/trureturing-mdbook/Problems/crown-order-polytope-ehrhart-nonnegativity.html) already gives the exact 13-gon counterexample, including the same trace and determinant route. We independently reproduced the coefficient and exclude that result from the solve tally. The follow-up asks for the asymptotic size and sign of any fixed positive-degree coefficient as the polygon grows.

**Theorem.** Let $`L_n(t)`$ be the ordinary Ehrhart polynomial of the order polytope of the full face lattice of an $`n`$-gon, including both extreme faces. For every fixed $`j\ge1`$ and $`n\to\infty`$,

```math
[t^j]L_n(t)=(-1)^{n-\lfloor j/2\rfloor}\frac{(2n)!}{\pi^{4n}}
\begin{cases}
\displaystyle \frac{5(2\pi)^{j-1}}{j!}\big(1+O_j(n^{-1})\big),&j\ \text{odd},\\[4pt]
\displaystyle \frac{4n(2\pi)^{j-2}}{j!}\big(1+O_j(n^{-1})\big),&j\ \text{even}.
\end{cases}
```

In particular every sufficiently large polygon has a negative coefficient: the linear one for odd $`n`$, the quadratic one for even $`n`$. This is not a uniform-in-$`j`$ sign theorem or a claim that the exact finite transition has been proved in every size.

## Transfer and double summation

Fix the integer labels of the empty and whole faces in a weak order-preserving labeling by $`0,\ldots,t`$. If the inclusive interval of labels has $`s`$ elements, it can sit in $`t+2-s`$ ways. Given the vertex labels, each edge label must be at least both neighbors. Reversing the vertex label indexing, the transition matrix is $`M_s(i,j)=\min(i,j)`$ for $`1\le i,j\le s`$. Thus

```math
L_n(t)=\sum_{s=1}^{t+1}(t+2-s)\mathrm{tr}(M_s^n).
```

The lower triangular all-ones matrix factors $`M_s`$ as $`U U^\top`$. Inverting gives the tridiagonal matrix with diagonal $`2,\ldots,2,1`$ and adjacent entries $`-1`$. Its shifted determinant satisfies $`D_0=1,D_1=1-z,D_s=(2-z)D_{s-1}-D_{s-2}`$, and $`\det M_s=1`$. Writing $`z=4\sin^2\theta`$ gives

```math
D_s(z)=\det(I-zM_s)=\cos((2s+1)\theta)/\cos\theta.
```

Let $`a_k=[\theta^{2k}](-\log\cos\theta)`$. The cosine product gives

```math
a_k=\frac{(4/\pi^2)^k}{k}\sum_{\ell\ge1,\ \ell\ \mathrm{odd}}\ell^{-2k}
=\frac{(4/\pi^2)^k}{k}(1+O(3^{-2k})).
```

Taking the formal logarithm,

```math
L_n(t)=n\sum_{k=1}^{n}a_k[z^n]\theta^{2k}F_k(t),
\qquad
F_k(t)=\sum_{s=0}^{t+1}(t+2-s)\big((2s+1)^{2k}-1\big).
```

The extra $`s=0`$ term is zero. Every identity in $`t`$, first given for nonnegative integers, holds as a polynomial by the following Bernoulli formula.

## The low-degree coefficient of the Bernoulli expression

Put $`x=t+5/2`$, $`y=t+2`$, and use $`\sum_{s=0}^{y-1}(s+1/2)^m=(B_{m+1}(x)-B_{m+1}(1/2))/(m+1)`$. Then

```math
F_k(t)=4^k\left(\frac{x B_{2k+1}(x)}{2k+1}
-\frac{B_{2k+2}(x)-B_{2k+2}(1/2)}{2k+2}\right)
-\frac{y(y+1)}2.
```

For $`j\ge1`$, differentiate. The term from the first product in which $`x`$ remains is $`x(2k)_{j-1}B_{2k+1-j}(x)`$. The two remaining terms combine to

```math
\left(\frac{j}{2k+1}-1\right)(2k+1)_{j-1}B_{2k+2-j}(x),
```

where $`(v)_i`$ is a falling factorial. For $`j\ge2`$ this multiplier is $`-(2k+1-j)(2k)_{j-2}`$, which is $`-(2k)_{j-1}(1+O_j(1/k))`$ for large $`k`$; for $`j=1`$ the Bernoulli index in this term is odd and only the exponential-size shift below matters. Evaluate at $`x=5/2`$, divide by $`j!`$, and use

```math
B_m(5/2)=B_m(1/2)+m\big((1/2)^{m-1}+(3/2)^{m-1}\big).
```

For fixed $`j`$ the last terms and the derivative of $`-y(y+1)/2`$ are exponentially small relative to the factorial-scale term. For odd $`m`$, $`B_m(1/2)=0`$; for $`m=2h`$,

```math
B_{2h}(1/2)=(-1)^h\frac{2(2h)!}{(2\pi)^{2h}}\big(1+O(2^{-2h})\big).
```

Consequently the leading Bernoulli term of $`[t^j]F_k(t)`$ is

```math
\frac{4^k}{j!}(2k)_{j-1}
\begin{cases}
(5/2)B_{2k+1-j}(1/2),&j\text{ odd},\\
-B_{2k+2-j}(1/2),&j\text{ even},
\end{cases}
```

with relative error $`O_j(k^{-1})`$. This is valid for large $`k`$; the finitely many smaller $`k`$ cause no difficulty in the uniform upper bounds below.

## Dominance of the final term

Let $`f(z)=\left(\arcsin(\sqrt z/2)/(\sqrt z/2)\right)^2`$; then $`\theta^{2k}=4^{-k}z^k f(z)^k`$. The coefficients of $`f`$ are nonnegative and at most one: the normalized arcsine series in this variable has its $`i`$-th coefficient at most $`4^{-i}`$, so convolution is bounded by $`(i+1)4^{-i}\le1`$. Hence for $`h=n-k`$ one has $`0\le [z^h] f(z)^k\le\binom{n-1}{h}`$.

Set $`\varepsilon=0`$ for odd $`j`$, $`1`$ for even $`j`$. The preceding formulas give a uniform-in-$`k`$ absolute bound

```math
a_k4^{-k}|[t^j]F_k(t)|\ \le\ C_j\,k^{\varepsilon-1}\frac{(2k)!}{\pi^{4k}},
```

and the reverse bound with a positive constant holds for all sufficiently large $`k`$. Divide the $`k`$-th summand by the absolute $`k=n`$ summand. Its ratio is at most

```math
C'_j (n/k)^{1-\varepsilon}\binom{n-1}{h}\pi^{4h}\frac{(2k)!}{(2n)!}.
```

For $`1\le h\le n/2`$, the factorial ratio is at most $`n^{-2h}`$, $`n/k\le2`$, and the sum of these bounds is $`O_j(1/n)`$ by the exponential series. For $`h>n/2`$, use $`(2k)!/(2n)!\le n!/(2n)!\le n^{-n}`$, $`n/k\le n`$, and $`\binom{n-1}{h}\le 2^{n-1}`$; this tail is smaller than any power of $`1/n`$. Thus the $`k=n`$ term gives the asymptotic. It is $`n a_n4^{-n}[t^j]F_n(t)`$. For odd $`j`$ the product of $`(2n)_{j-1}`$ and $`(2n+1-j)!`$ is $`(2n)!`$; for even $`j`$ the product with $`(2n+2-j)!`$ is $`(2n+2-j)(2n)!`$. Substituting these into the Bernoulli term gives the displayed constants and signs.

## Checks and boundaries

The determinant/interpolation screen recovered the known first 13-gon witness, nothing novel there. It also reproduces the predicted eventual parity on many finite cases and an increasing band of alternating low coefficients. The theorem uses coefficient asymptotics, not the finite screen. The exact all-$`n`$, all-$`j`$ sign pattern remains a distinct question. Targeted searches for parity/asymptotics for the full polygon face-lattice order polytope, including the Omega result and public formal repositories, found the finite counterexample and ordinary crown results, not the fixed-degree theorem. Candidate priority, not certified.
