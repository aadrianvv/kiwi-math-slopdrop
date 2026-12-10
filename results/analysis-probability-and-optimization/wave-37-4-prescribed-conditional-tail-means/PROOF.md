> **ID:** `Wave 37.4` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2025
> **Target / Source:** [MathOverflow 489275](https://mathoverflow.net/q/489275)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof handles finite-moment question; retained scope is exact realizability of arbitrary divergent growth for entire MGFs.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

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
