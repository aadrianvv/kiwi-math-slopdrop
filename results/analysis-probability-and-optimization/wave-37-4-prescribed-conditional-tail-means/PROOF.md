> **ID:** `Wave 37.4` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2025
> **Target / Source:** [MathOverflow 489275](https://mathoverflow.net/q/489275)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof handles finite-moment question; retained scope is exact realizability of arbitrary divergent growth for entire MGFs.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-37-4.md)

---

# Exact prescription of iterated conditional tail means, with an entire MGF

[Olle, MathOverflow 489275 (2025)](https://mathoverflow.net/questions/489275/maximal-growth-of-a-family-of-non-linear-first-order-recurrence-relation-obtaine)
asks how fast the iteration μ_0=E X, μ_(n+1)=E[X | X≥μ_n] may grow,
specifically including when a moment-generating function exists.
The more basic finite-(1+δ)-moment question already has a
[public refutation](https://github.com/lefttosolve2/open-math-agents/pull/166248).
The full growth question under the MGF hypothesis has no upper
envelope: even with an everywhere positive smooth density on
(0,∞) and an entire moment-generating function, the iterates
are **exactly the arbitrary prescribed strictly increasing unbounded
sequence of positive numbers**. Here full means the separately
published MGF growth question, not new credit for the prior refutation.

### Statement

Call a random variable $`X`$ *admissible* if $`X>0`$ almost surely, $`X`$ has no atoms,
$`X`$ is unbounded and $`\mathbb E X<\infty`$. For admissible $`X`$ put
$`\mu_0=\mathbb E X`$ and $`\mu_{n+1}=\mathbb E[X\mid X\ge\mu_n]`$ $`(n\ge0)`$.

**Theorem.** (a) For every admissible $`X`$ the sequence $`(\mu_n)_{n\ge0}`$ is positive,
strictly increasing and tends to $`+\infty`$.
(b) Conversely, for every sequence $`0<c_0<c_1<\cdots`$ with $`c_n\to\infty`$ there is an
admissible $`X`$ with a $`C^\infty`$ density that is strictly positive on $`(0,\infty)`$, with
$`\mathbb E e^{zX}`$ finite for every $`z\in\mathbb C`$ (entire moment-generating
function), and with $`\mu_n=c_n`$ for all $`n\ge0`$.

Source question (Olle, MO 489275, 11 March 2025, unanswered as of 11 Dec 2026): for a
continuous, almost surely positive, unbounded $`X`$ with finite first moment, what is the
maximal growth of $`\mu_n`$ under assumptions such as $`X\in L^{1+\delta}`$, more concrete
tail assumptions, "or even existence of moment generating function"; as a first step, is
$`\limsup_n \log(\mu_n)/n<\infty`$ whenever $`X\in L^{1+\delta}`$? The theorem answers this
completely: under any of these hypotheses (an entire MGF implies all of them) there is no
growth bound at all, and (a) is the only constraint. In particular it gives a negative
answer to the displayed $`L^{1+\delta}`$ question.

### Necessity

For positive unbounded atomless X of finite first moment,
the conditional tail mean at x is continuous in x (dominated
convergence in numerator and denominator, the latter positive)
and strictly exceeds x. Thus the iterates are positive and strictly
increasing, and a finite limiting value would be a fixed point.
They must diverge.

### Sufficiency

Given 0<c_0<c_1<… tending to infinity, put c_(-1)=0. We will
make the mass of [c_(n−1),∞) equal to Q_n and its first moment
equal to Q_nc_n for each n≥0. Start with Q_0=1. Choose Q_(n+1)>0
so small that

```math
Q_{n+1}/Q_n < (c_n-c_{n-1})/(c_{n+1}-c_{n-1}), \\
Q_{n+1} \le 2^{-n-1} \exp(-c_{n+1}^2).
```

Let I_n=(c_(n−1),c_n). The required mass and moment for I_n are

```math
p_n=Q_n-Q_{n+1}, \\
p_n v_n=Q_nc_n-Q_{n+1}c_{n+1}.
```

They satisfy p_n>0 and c_(n−1)<v_n<c_n: the latter upper
inequality is immediate, and the lower one rearranges to the first
condition on the ratio. Any densities on the intervals with these
masses and means will do. In particular compactly supported smooth
symmetric bumps centered at v_n suffice for an atomless smooth
density.

To make it positive everywhere, first choose a smooth h>0 on
(0,∞) whose mass H_n on I_n is strictly less than

```math
p_n \min(v_n-c_{n-1},c_n-v_n) / [2(c_n-c_{n-1})].
```

Such an h exists: take a locally finite smooth partition of unity
on (0,∞) with each function supported in a bounded interval
whose closure meets only finitely many of the I_n's. Enumerate
the nonnegative functions as ψ_j, j≥1. Multiply each by
a positive coefficient small enough to spend less than the
fraction 2^(−j) of each bound it meets, then sum.
The mass and moment still needed in I_n are p_n−H_n and
p_nv_n−∫_(I_n) x h(x)dx. Their quotient is in I_n:
relative to each endpoint, h can use at most H_n times the
interval length of the strictly positive prescribed margin.
Thus add a normalized smooth symmetric bump at that quotient,
scaled to mass p_n−H_n. The added bumps are locally finite
and h gives positivity including at the threshold points.

Telescoping now gives all the prescribed masses and moments,
since Q_n and Q_nc_n tend to zero. Consequently μ_0=c_0, and
conditioning at c_n yields c_(n+1) exactly. Finally the contribution
from I_n at |z|≤T to ∫exp(zx)dP is at most Q_ne^(Tc_n);
for n≥1 these bounds are uniformly summable on every compact
set of z by the second choice of Q_n. The MGF is entire.
One could impose any countable list of additional integrability
bounds by making Q_n smaller, without changing the means.

### Prior-scope audit

The cited public Lean refutation uses a particular doubly exponential
sequence of disjoint uniform blocks and weights t_k^−2; its
hypotheses and proof give a finite 3/2 moment and failure of universal
exponential growth, not an entire MGF or arbitrary exact orbit
prescription. The contribution here is exact general prescription
under the stronger tail regularity, addressing the source's question
under an MGF assumption. No matching theorem was located in the scoped
searches. Standard partition-of-unity and telescoping tools are not
novel claims.

## Prior work and what is new

The conditional tail mean is $`m(x)=x+e(x)`$, where $`e(x)=\mathbb E[X-x\mid X>x]`$ is the
classical mean residual life (mean excess) function; for continuous laws $`e`$ determines
the law (e.g. Hall and Wellner, "Mean residual life", in *Statistics and Related Topics*,
North-Holland 1981, pp. 169–184), so realizing a prescribed orbit is an interpolation problem
for $`m`$, and the construction above solves it directly by prescribing masses and first
moments on the intervals $`(c_{n-1},c_n)`$. Searches of arXiv, Zenodo, MathOverflow/Math.SE
and the web (December 2026, queries listed in the review report) found no paper or note
studying the iteration $`\mu_{n+1}=\mathbb E[X\mid X\ge\mu_n]`$ or answering MO 489275; the
question has no answers on MathOverflow. The finite-$`(1+\delta)`$-moment refutation
credited in the header (open-math-agents pull request 166248) is recorded on
[Left to Solve, MO 489275](https://lefttosolve.com/p/mo-489275) as a Lean-accepted refutation
dated 4 December 2026 of the formal statement "for every atomless positive unbounded
$`X\in L^{1+\delta}`$ there is $`C`$ with $`\log\mu_n\le Cn`$ for all $`n\ge1`$" (the pull
request itself could not be opened: GitHub unreachable during the review). It is a special
case of part (b), since an entire MGF gives all moments. What this writeup adds: the complete answer —
the necessary conditions (a) and their exact realizability (b) with an entire MGF and a
smooth positive density. The tools (telescoping masses and moments, partition of unity) are
standard and not claimed as new.

## Reproducibility

The proof uses no computation and none is bundled.
