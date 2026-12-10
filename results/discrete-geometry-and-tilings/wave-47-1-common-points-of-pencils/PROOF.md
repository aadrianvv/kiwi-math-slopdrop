> **ID:** `Wave 47.1` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2011
> **Target / Source:** [MathOverflow 73734](https://mathoverflow.net/q/73734)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** [Demoted before release: parent solved] Dec 5, 2026 Lean PR #174012 already proved the original M=9n O(n) claim on MO 73734. Retained only for the variable-M O(n + n^2/M) extension and 2n-1 construction.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The common points of many pencils of lines
**Exact answer to [Sukhada Fadnavis, MathOverflow 73734](https://mathoverflow.net/questions/73734/intersection-of-pencils-in-mathcalr2?r=31) (2011).** The common set of $`9n`$ pencils has $`O(n)`$ points. This holds for distinct centers merely not all collinear; no general-position hypothesis is needed. More generally, if $`M\ge3`$ distinct centers are not all collinear and each pencil has at most $`n`$ lines, then

```math
|S|=O\left(n+\frac{n^2}{M}\right)
```

with an absolute constant. In the $`9n`$ setting one can have at least $`2n-1`$ common points, answering the question raised in the comments.

## Initial reductions
Any finite subset of $`S`$ obeys the bounds below, so they also rule out an infinite $`S`$. One always has $`|S|\le n^2+n`$: choose two centers on a line missing a third center. Outside the line each common point is a unique intersection of a line from one pencil and a distinct line from the other, while on the line the third pencil covers at most $`n`$ points. Thus assume $`n\ge3`$. When $`M>n`$, retain only $`n`$ centers including a noncollinear triple; the new common set contains the old one, so it suffices to prove the bound for $`3\le M\le n`$.

Write $`X`$ for the centers and remove them from $`S`$ temporarily. Their total contribution is at most $`M\le n`$. Let $`N`$ be the size of the remaining common set, and let $`k_\ell=|\ell\cap X|`$ for each distinct line used by the pencils. Let $`s_\ell`$ be the number of remaining common points on that line. For each common point and each center, exactly one line through them can account for the incidence. Therefore

```math
MN\le \sum_\ell k_\ell s_\ell.
```

We may count every center on a line even if that line was not chosen in one such center's pencil; this overcount only strengthens the upper-bound argument.

## If one line carries a fixed fraction of the centers

Let $`\ell_0`$ contain $`r\ge\delta M`$ centers, with an absolute constant $`\delta>0`$ chosen below. For these $`r`$ centers, all pencil lines except $`\ell_0`$ are pairwise distinct across different centers: any shared line would contain their pair and thus equal $`\ell_0`$. With $`N_0=|S\setminus\ell_0|`$ after center removal, the $`r`$ pencils give at least $`rN_0`$ incidences with at most $`rn`$ distinct lines. The [Szemerédi–Trotter bound](https://trotter.math.gatech.edu/papers/38.pdf) gives

```math
rN_0\le C((rnN_0)^{2/3}+rn+N_0).
```

If $`r\ge2C`$ we absorb the last term and obtain $`N_0=O(n+n^2/r)`$. If $`r<2C`$, then $`M`$ is bounded in terms of $`\delta`$ and the elementary $`n^2+n`$ bound suffices. Since a center outside $`\ell_0`$ exists, at most $`n`$ common points lie on $`\ell_0`$.

## Otherwise: weight the ordinary incidence estimate

Suppose $`K=\max_\ell k_\ell<\delta M`$. At most $`Mn`$ underlying lines have weight 1. Their contribution is at most $`C((MnN)^{2/3}+Mn+N)`$. For every dyadic $`q\ge2`$ group the lines with $`q\le k_\ell<2q`$; their number is

```math
L_q=O(M^2/q^3+M/q)
```

by the rich-line form of Szemerédi–Trotter. It follows directly from the incidence estimate by using $`qL_q`$ as a lower bound for incidences with $`X`$ and absorbing the additive $`L_q`$ term above a constant threshold; smaller $`q\ge2`$ are covered by the pair bound. Each group's contribution is bounded by an absolute multiple of

```math
q\bigl(N^{2/3}L_q^{2/3}+N+L_q\bigr)
\ll N^{2/3}(M^{4/3}/q+M^{2/3}q^{1/3})+qN+M^2/q^2+M.
```

These are geometric sums except the last $`M`$ term. Summing through $`K`$ gives

```math
\sum_\ell k_\ell s_\ell
\ll N^{2/3}\bigl((Mn)^{2/3}+M^{4/3}+M^{2/3}K^{1/3}\bigr)
+Mn+M^2+M\ln(2M)+K N .
```

In $`M\le n`$ the first bracket is $`O((Mn)^{2/3})`$ and the non-$`N`$ terms together are $`O(Mn)`$. Choose the absolute $`\delta`$ small enough to absorb the implicit constant times $`K N`$ into $`MN`$. This yields

```math
MN\ll (MnN)^{2/3}+Mn,
```

hence $`N=O(n+n^2/M)`$ as required.

## A lower construction for arbitrarily many pencils

On the horizontal axis mark $`(i,0)`$ for $`1\le i\le n`$. Mark also $`(i/2,1/2)`$ for $`1\le i\le n-1`$. Use one off-axis center $`(0,1)`$, with the $`n`$ lines to the axis marks, and any number of distinct centers on the axis disjoint from the marks. An axis center uses the axis and at most one line per off-axis mark. Every pencil thus covers all $`2n-1`$ marks. The example uses centers that are not all collinear (but permits collinear triples), precisely the broader hypothesis of the upper bound.

## Prior and scope

The standard incidence theorem and its rich-line consequence are prior. The thread contains a prior projective regular-polygon example for $`n`$ pencils and mentions a withdrawn incomplete attempt, but does not state a proof for noncollinear centers with arbitrary collinear subcollections. The [Left to Solve record](https://lefttosolve.com/p/mo-73734) explicitly formalizes the “not all collinear” case and was marked open when checked. Exact ID, author, line-pencil and weighted incidence searches across the internal archive, literature and indexed agent/GitHub/Lean sources found no matching answer. The rich-center versus weighted-incidence argument and the $`2n-1`$ construction are the contributions; no exact optimal constant is claimed.
