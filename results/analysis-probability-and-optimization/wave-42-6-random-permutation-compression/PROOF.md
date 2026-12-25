> **ID:** `Wave 42.6` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2023
> **Target / Source:** [MathOverflow 450851](https://mathoverflow.net/q/450851)
> **Verification Status:** ✅ `wave42_6_ranked_closure` proves the complete ranked claim in Lean 4: absolute-constant `min(1,p/√d)` order for the actual matrix supremum, failure of every uniform `√(p/d)` bound, the large-ratio limit one, and the matrix/subspace identification. [Full scope and strict 29-module replay](../../../formalization/WAVE42-6-SCOPE.md), with 41 allowed-axiom reports.
> **Scope & Prior-Work Credit:** Credits MO 450851 Frobenius upper baseline; retained contribution is sharp operator-norm order and worst-subspace lower bound.
> **Epistemic Status:** AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened and kernel-checked in Lean 4. Peer review remains open.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-42-6.md)

---

# The sharp worst-case norm of a compressed random permutation

**Theorem.** For $`d\ge2`$ and $`1\le p\le d-1`$, let

```math
F(d,p)=\sup_{V^\top V=I_p,\ V^\top\mathbf1=0}\mathbb E_P\|V^\top P V\|_\mathrm{op},
```

where $`P`$ is a uniformly random permutation matrix of order $`d`$. Then uniformly in $`p,d`$,

```math
F(d,p)\asymp \min\{1,p/\sqrt d\}.
```

In particular the proposed bound $`O(\sqrt{p/d})`$ in [Wen, MO450851 (2023)](https://mathoverflow.net/questions/450851/expectation-of-the-operator-norm-of-projection-of-a-random-permutation-matrix) fails without additional assumptions on the subspace. This answers the uniform-bound question up to absolute constants; it does not claim exact finite-dimensional optimizer classification.

## Upper bound (the source's Frobenius argument)

Let $`\Pi=VV^\top`$. Uniform conjugation averages $`\Pi`$ to $`p/(d-1)`$ times the orthogonal projection onto $`\mathbf1^\perp`$: the average is permutation-invariant, annihilates $`\mathbf1`$, and has trace $`p`$. Hence

```math
\mathbb E\|V^\top P V\|_{\mathrm F}^2
=\mathrm{tr}\big(V^\top\mathbb E[P\Pi P^\top]V\big)=p^2/(d-1).
```

Cauchy–Schwarz and the deterministic bound $`\|V^\top PV\|_\mathrm{op}\le1`$ give the upper estimate.

## Matching lower bound with sparse balanced blocks

It suffices first to take $`d\ge64`$ and $`p\le \sqrt d/4`$. Set $`m=2\lfloor\sqrt d/(2p)\rfloor`$ and $`q=pm`$, so $`\sqrt d/2\le q\le\sqrt d`$ and $`m`$ is an even positive integer. Put the $`p`$ columns of $`V`$ on disjoint $`m`$-element supports, each with half its nonzero entries $`+1/\sqrt m`$ and half $`-1/\sqrt m`$. They are orthonormal and orthogonal to $`\mathbf1`$. Write $`S`$ for the union of their supports. On the event $`|P(S)\cap S|=1`$, exactly one summand in the entire $`p`$-by-$`p`$ compression is nonzero. Its magnitude is $`1/m`$, so the operator norm is $`1/m\ge p/\sqrt d`$.

The probability of that event is

```math
\frac{q^2}{d}\,\frac{\binom{d-q}{q-1}}{\binom{d-1}{q-1}}.
```

Indeed choose the unique ordered source–image pair in $`S\times S`$, then all remaining images of $`S`$ must land outside $`S`$. The ratio of binomial coefficients is the product over $`j=0,\dots,q-2`$ of $`1-(q-1)/(d-1-j)`$. All subtracted quantities are at most $`1/2`$ and their sum is at most $`(q-1)^2/(d-q+1)\le2`$. Thus the product is at least $`e^{-4}`$ by $`\log(1-x)\ge-2x`$ on $`[0,1/2]`$. Also $`q^2/d\ge1/4`$. This proves a uniform constant times $`p/\sqrt d`$ in the small-$`p`$ range.

Compression norm cannot decrease when enlarging the subspace: it is the supremum of $`|\langle x,Py\rangle|`$ over two unit vectors in that subspace. For $`p>\sqrt d/4`$, enlarge the above example at $`p_0=\lfloor\sqrt d/4\rfloor\ge\sqrt d/8`$ within $`\mathbf1^\perp`$. This gives an absolute positive lower bound. For the finite set $`2\le d<64`$, containing a unit vector supported on a coordinate pair with opposite entries gives a positive absolute bound from the event that the pair is mapped to itself, of probability $`1/\binom d2`$.

## The high-dimensional limit

There is a second simple lower bound that tends to one whenever $`p/\sqrt d\to\infty`$. Use the space of vectors supported on a fixed $`(p+1)`$-element set and summing to zero. If its support and the permuted support intersect in at least two coordinates, their two sum-zero spaces intersect nontrivially, giving norm one. The intersection size is hypergeometric with mean $`(p+1)^2/d`$ and variance at most its mean, so it is at least two with probability tending to one in this regime. Moreover, for $`2p>d-1`$, *every* such $`p`$-dimensional subspace has a nonzero intersection with its permuted copy inside $`\mathbf1^\perp`$ for every $`P`$, so the norm is always one.

## Prior work and what is new

The source (Kaiyue Wen, MO 450851, July 2023; the question writes $`n`$ for $`d`$ and asks what bound on $`\mathbb E_P\|V^\top PV\|_2`$ holds for a fixed subspace) already supplies the Frobenius upper estimate $`O(p/\sqrt d)`$ and conjectures $`O(\sqrt{p/d})`$; the question has no answers. We claim the matching worst-subspace lower construction and the consequent negative answer to the conjecture, not the upper estimate. The ingredients (permutation-averaging of a projection, hypergeometric overlap counts) are elementary. Exact-ID and mathematical formulation searches located no matching answer.

## Reproducibility

Role: **SANITY-ONLY** — no finite computation enters the proof. Command (from this directory): `python3 checks/replay_permutation_compression.py` (standard library; under 1 s). It enumerates all permutations for five small (d, p, m) to check the exact one-overlap probability formula and the Frobenius second moment p²/(d−1), then checks the bound q²/d·C(d−q,q−1)/C(d−1,q−1) ≥ e^{−4}/4 for 64 ≤ d ≤ 160. Expected last line: `uniform overlap lower bound verified on d=64..160`.

The replay verifies the exact one-overlap count and Frobenius moment independently by enumerating small permutations, and checks the probability estimate over a small parameter grid. No finite sweep enters the proof.
