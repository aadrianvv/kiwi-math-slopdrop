> **ID:** `Wave 31.8` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2026
> **Target / Source:** [arXiv:2608.19050 Conjecture 1.10(1)](https://arxiv.org/abs/2608.19050)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/online_embedding_alternating.py`](checks/online_embedding_alternating.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Rigorous proof of the alternating online-embedding constant (Aug 2026 source gave numerical/conjectural value).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The alternating-permutation embedding constant and its logarithmic correction

**Exact published target:** Altschuler–Dubroff–Tikhomirov, [arXiv:2608.19050, Conjecture 1.10(1)](https://arxiv.org/html/2608.19050v1#S1.SS3). This answers the first clause in full. It does not assert that the alternating sequence is the asymptotic or finite minimizer (clauses 2–3).

Let $`\beta(\pi)`$ be the minimum expected number of observations to embed the target permutation $`\pi`$ online in an independent uniform stream, as in the source. Write $`\mathrm{Alt}_n=21\oplus21\oplus\cdots`$ with a final singleton when $`n`$ is odd. There is a unique $`x_*\in(0,1)`$ with

```math
\frac{1/x_*-x_*}{2}+\log x_*=1.
```

Then

```math
\beta(\mathrm{Alt}_n)=
c_\mathrm{alt}n^2+\frac{D^2-4}{24}\,n\log n+O(n),
\qquad D=\sqrt{x_*}+1/\sqrt{x_*},\qquad
c_\mathrm{alt}=\frac{D^2}{16}
=\min_{0<x<1}\frac{(1+x)(1-\log x)}{8(1-x)}.
```

In particular the conjectured constant exists and is approximately $`0.4883197422`$. The second-order term and the periodic-block generalization below are extra, not separately counted.

## 1. The large-continuation expansion

We use the source's exact Bellman theorem for two child costs $`p,q\ge0`$. Denote its value by $`F(p,q)`$. Equivalently, it is the unique $`z`$ satisfying

```math
\int_0^1\left(z-\frac{p}{x}-\frac{q}{1-x}\right)_+\,dx=1.
```

Indeed the source minimizes the average of the continuation cost on an interval plus the reciprocal interval length. To see the equivalence, rearrange the inequality that a given interval have value at most $`z`$; the optimal integral of $`z-p/x-q/(1-x)`$ over an interval is its positive-part integral since that cost function is convex. The integral is strictly increasing past the minimum continuation cost and eventually unbounded.

Fix $`p\ge0`$. For $`t=\sqrt q\to\infty`$, put $`z=t^2+d t`$ and $`u=t x`$. The integral becomes

```math
I_t(d)=\int_0^t\left(d-u-\frac pu-\frac{u^2}{t-u}\right)_+\,du.
```

Omit $`p/u`$ when $`p=0`$. The support for $`d`$ bounded above by a constant is contained in the bounded interval $`0\le u\le d`$. Define $`D_p`$ uniquely by

```math
I_\infty(D_p)=\int_0^\infty(D_p-u-p/u)_+\,du=1.
```

In particular $`D_0=\sqrt2`$; for $`p>0`$, $`D_p>2\sqrt p`$. Write $`A<B`$ for the two roots of $`u+p/u=D_p`$, with $`A=0,B=D_p`$ if $`p=0`$. Thus $`A+B=D_p,\ AB=p`$ in both cases. Set

```math
E_p=\frac{1}{B-A}\int_A^B u^2\,du=\frac{D_p^2-p}{3}.
```

Uniformly on a fixed bounded support, $`u^2/(t-u)=u^2/t+O_p(t^{-2})`$. For $`d=D_p+E_p/t`$, integration of the perturbed integrand over the old positive interval gives $`1+O_p(t^{-2})`$ by the choice of $`E_p`$. Taking the positive part over the actual interval makes only an $`O_p(t^{-2})`$ error: the change in sign is confined to $`O_p(t^{-1})`$ neighborhoods of the simple roots, and the magnitude on those neighborhoods is $`O_p(t^{-1})`$. For $`p=0`$ the fixed integration boundary 0 is not a root and does not change this argument. Moreover $`I_t`$ has slope uniformly bounded below near $`D_p`$, since a fixed closed subinterval of $`(A,B)`$ stays strictly positive. Therefore the exact root has $`d=D_p+E_p/t+O_p(t^{-2})`$. We conclude

```math
F(p,t^2)=t^2+D_p t+E_p+O_p(t^{-1}),\qquad
\sqrt{F(p,t^2)}=t+\frac{D_p}2+\frac{C_p}{t}+O_p(t^{-2}),
\quad C_p=\frac{D_p^2-4p}{24}.
```

## 2. Iterating on the right spine

The binary decomposition used in the source reads the first entry as root and recursively separates smaller and larger entries. In $`\mathrm{Alt}_{2m}`$ the root is 2, the left subtree is a singleton of cost 1, and the right subtree is $`\mathrm{Alt}_{2m-2}`$. The odd sizes obey the same iteration starting at a singleton instead of an empty tree. Thus $`b_{m+1}=F(1,b_m)`$, with $`b_0=0`$ or 1. These sequences diverge: directly in the Bellman average $`F(p,q)\ge q+1`$ for nonnegative $`p,q`$. Write $`D=D_1`$ and $`C=C_1`$. With $`t_m=\sqrt{b_m}`$, the expansion gives first $`t_m=\Theta(m)`$, then $`t_m=(D/2)m+O(\log m)`$, and after substitution in the recurrence

```math
t_m=\frac D2m+\frac{2C}{D}\log m+O(1).
```

For the last implication, $`1/t_m=2/(Dm)+O(\log m/m^2)`$; its remainder and the $`O(t_m^{-2})`$ terms are summable. Squaring gives $`b_m=D^2m^2/4+2Cm\log m+O(m)`$. Substituting either $`n=2m`$ or $`n=2m+1`$ proves the stated formula.

More generally for a fixed nonempty permutation block $`\tau`$ of size $`s`$, let $`p_1,\dots,p_j`$ be the costs of the successive left subtrees along its right spine, including zero for an absent left subtree. For $`\tau^{\oplus m}`$ the right spine is the spine of $`\tau`$ repeated $`m`$ times. One iteration along each block, from the end back toward its root, therefore maps $`t`$ to $`t+a+c/t+O_\tau(t^{-2})`$ with $`a=\tfrac12\sum_\ell D_{p_\ell}`$ and $`c=\sum_\ell C_{p_\ell}`$. The same summation proves
$`\beta(\tau^{\oplus m})=a^2m^2+2c\,m\log m+O_\tau(m)`$, including the exact leading constant per $`(ms)^2`$.

## 3. Identifying the given variational formula

For $`p=1`$, put $`x=A/B=A^2\in(0,1)`$. Since $`AB=1`$ and $`D=A+B`$,

```math
I_\infty(D)=D(B-A)-(B^2-A^2)/2-\log(B/A)
=\tfrac12(1/x-x)+\log x.
```

The right-hand side is strictly decreasing from infinity to zero; its derivative is $`-(1-x)^2/(2x^2)`$. The derivative of the proposed objective has the sign of $`2x(1-\log x)-(1-x^2)`$, i.e. the sign of $`1-I_\infty(D(x))`$. Thus the minimum is uniquely at $`x_*`$. There $`1-\log x_*=(1-x_*^2)/(2x_*)`$, and the objective is $`(1+x_*)^2/(16x_*)=D^2/16`$. This is exactly the source's formula (natural logarithms).

**Prior scope.** The Bellman theorem and the conjectured leading expression are credited to the source. Targeted searches for the title/arXiv ID, conjecture and constant, including public proof registries, found no matching proof. The code only checks the algebra and asymptotic expansion; it does not count numerical comparisons as proof of the remaining minimization clauses.

**Replay.** checks/online_embedding_alternating.py used 55-decimal independent integration to check 42 finite Bellman values and both expansion terms across six fixed left subtree costs, also matching the variational evaluation. The numerical shortlist additionally found no split beating the alternating update through size 250 in floating point; this is only an exploratory screen for clauses 2–3.
