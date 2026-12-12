> **ID:** `Wave 34.4` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2022
> **Target / Source:** [MathOverflow 419169](https://mathoverflow.net/q/419169)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/discrete_cosine_sign.py`](checks/discrete_cosine_sign.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED; the same pointwise theorem, in a more general form and with a different proof, is in Z. He, Zenodo 10.5281/zenodo.25030156 (created 10 Dec 2026, 03:11 UTC) — [report](../../../review/reports/wave-34-4.md)
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25030156](https://doi.org/10.5281/zenodo.25030156)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.

---

# The pointwise sign of the odd-power cosine convolution

**Scope.** [Tamir Dror, MathOverflow 419169](https://mathoverflow.net/questions/419169/inequality-of-product-of-discrete-cosines)
already had a proof of the double-sum inequality. His edit explicitly
raises the stronger pointwise convolution sign claim. We prove that
claim, with strict sign away from cosine zeros, and handle both odd
and even cycle orders. A [public Lean record](https://lefttosolve.com/p/mo-419169)
formalizes the original double sum only; its displayed statement
does not include the pointwise claim.

For an integer k≥1, set f_a(x)=cos(2πx/k)^a on Z/kZ. For odd positive
integers a,b,

```math
\mathrm{sgn}\big(\sum_{x\in\mathbb Z/k\mathbb Z}
f_a(x) f_b(z-x)\big)=\mathrm{sgn}\cos(2\pi z/k).
```

Here the convolution is zero exactly when $`\cos(2\pi z/k)=0`$ (only possible for
$`4\mid k`$). Dror's edit prints the multiplier as $`\cos(z)`$; it is read here as
$`\cos(2\pi z/k)`$, the only reading under which the claim holds (literally in radians it
fails already for $`k=3`$, $`a=b=1`$, $`z=1`$, where the convolution is $`-3/4`$).

## 1. An antiperiodic kernel lemma

Let F,G be positive even weights on [-m,m]∩Z, nonincreasing with
the absolute value of the argument. Let K≥2m+1. For a centered
integer target j with |j|≤m, give the pairs (u,v) in that support
with u+v≡j mod K weight F(u)G(v), positive if u+v=j and negative
if u+v=j±K. The signed sum is positive, indeed at least
F(j)G(0).

By evenness assume j≥0. The wrap sum j+K is impossible. A pair
with u+v=j−K has both u,v<0. Writing x=−u,y=−v yields
x+y=K−j and x,y in [K−j−m,m]. Map it to the ordinary pair

```math
u'=x-(K-j-m),\qquad v'=y-(m-j).
```

These integers are nonnegative, within support, and sum to j.
The map is injective, and u'≤x,v'≤y, so monotonicity means its
positive term is at least the wrapped term it cancels.
Moreover u'≤2m+j−K≤j−1, so it leaves the ordinary pair (j,0)
unused. This proves the lemma; if there are no wrap pairs the
conclusion is immediate.

## 2. Transfer to cosine samples

For k odd let m=(k−1)/2 and relabel x by the centered representative
u of 2x mod k. This is a bijection. Since 2x=u+tk with t and u
of the same parity,

```math
f_a(x)=(-1)^u\cos(\pi u/k)^a.
```

Represent 2z mod k by j. For u+v=j+s k, the signs of the product
are (-1)^{u+v}=(-1)^j(-1)^s. The positive magnitudes are exactly the
weights of the lemma with K=k; they are even and nonincreasing
on [-m,m]. The convolution has sign (-1)^j, the sign of f_1(z).

For k=2K even, f_a(x+K)=−f_a(x) and similarly for f_b. The convolution
is even and also antiperiodic under a shift by K. Reduce representatives
modulo K to a centered interval. When K is odd, use m=(K−1)/2.
When K is even the two antipodal representatives ±K/2 of the boundary
residue have cosine zero; omit that residue and use m=K/2−1 for the
nonzero weights. If the target is precisely that boundary residue,
evenness and antiperiodicity imply its convolution value is zero.
Otherwise reduce to |j|≤m. For each supported pair u,v of representatives
with u+v≡j mod K, the two possible lifts of x give equal terms and
the signs are + for u+v=j, − for one wrap. Thus the convolution at
the centered j is twice the antiperiodic kernel sum, strictly positive.
The sign at all original z follows by antiperiodicity.

## 3. Consequences for Dror's double sum

Group the double sum by z=x+y. For odd c each summand f_c(z)
times the convolution is nonnegative. At z=0 its value is
sum_x cos(2πx/k)^{a+b}, at least 1 for odd k because x=0 contributes 1.
For even k, the two terms z=0 and z=k/2 contribute equal values,
each at least 2, yielding the conjectured even bound 4 from the
author's comment. At any fixed k both bounds are best possible over
odd exponents: send all three exponents to infinity, leaving only
indices where |cos|=1. For the finite exponents the odd bound is
strict for k>1 and the even bound strict for k>4, because the
z=0 component then already receives a positive contribution from
an index with 0<|cos|<1. The exceptional k=1,2,4 are equalities
by direct evaluation.

## Prior work and what is new

- The double-sum inequality (bound 1 for odd $`k`$) is Dror's own, proved combinatorially and
  stated in the source; a Lean formalization of that double sum for odd $`k`$ is recorded on
  [Left to Solve](https://lefttosolve.com/p/mo-419169) (29 Nov 2026), where it is classified as
  a known result. The even bound 4 is Dror's conjecture in a comment on the source.
- **The pointwise sign theorem is also in** Z. He, "Pointwise signs of odd cosine convolutions
  under reflection", Zenodo, [10.5281/zenodo.25030156](https://doi.org/10.5281/zenodo.25030156),
  dated 10 December 2026: for any finite reflection-invariant measure $`\mu`$ on the circle,
  $`C(\theta)=\int\cos^au\cos^b(\theta-u)\,d\mu(u)`$ satisfies $`C(\theta)\cos\theta\ge0`$, with
  exactly the sign and zeros of $`\cos\theta`$ when $`\int\cos^{a+b}d\mu>0`$; counting measure on
  the $`k`$-th roots of unity gives the statement above for every $`k`$. He's proof expands
  $`\cos(\theta-u)=\cos\theta\cos u+\sin\theta\sin u`$ and uses reflection to kill the odd
  powers of $`\sin u`$, leaving a sum of terms with even exponents. The same note derives the
  bounds 1 and 4, the equality cases $`k=1,2,4`$ and the sharpness as the exponents tend to
  infinity, and notes that the literal multiplier $`\cos(z)`$ is false. He's record was created
  on 10 December 2026 at 03:11 UTC, before this collection's public release.

Comparison. In both: the pointwise sign with the same zeros for every $`k`$, the bounds 1
and 4, equality exactly at $`k=1,2,4`$, and sharpness as the exponents tend to infinity. Only in
He's note: the statement for an arbitrary reflection-invariant finite measure, and the
trigonometric-expansion proof. Only in this entry: the combinatorial proof through the
antiperiodic kernel lemma of §1 (an injection of wrapped pairs into ordinary pairs), which
also gives the quantitative lower bound $`F(j)G(0)`$ for the centered kernel sum.

## Reproducibility

`python3 results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/checks/discrete_cosine_sign.py`
(Python 3 standard library, about 0.6 s) checks the kernel lemma's bound $`\ge F(j)G(0)`$ in
exact integer arithmetic for random nonincreasing weights ($`m\le12`$,
$`2m+1\le K\le2m+7`$), and the sign statement in floating point for $`k\le47`$ and odd
$`a,b\le15`$ (cosine zeros set exactly). Expected output:
`19110 exact antiperiodic weight checks; 72192 trigonometric checks passed.` The proof does not
use it (SANITY-ONLY).
