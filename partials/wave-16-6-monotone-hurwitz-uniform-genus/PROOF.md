> **ID:** `Wave 16.6` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2025
> **Target / Source:** [Coulter–Do–Moskovsky, Conjs. 3.13–3.14](https://arxiv.org/abs/2308.04015) (arXiv 2023; Canad. J. Math. 2025)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_hurwitz_uniform_bounds.py`](checks/replay_hurwitz_uniform_bounds.py), [`checks/scan_monotone_hurwitz.py`](checks/scan_monotone_hurwitz.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-16-6.md)

---

# A uniform O(d log d) genus bound for deformed monotone Hurwitz interlacing

**Partial result toward Coulter–Do–Moskovsky, Conjectures 3.13–3.14**
([primary source](https://arxiv.org/abs/2308.04015)).
Let $`d\ge2`$ be the permutation degree, $`\mu\vdash d`$ a cycle profile,
and $`r=d+\ell(\mu)-2+2g`$. If $`r\ge100d\log(10d)`$, its nonzero
deformed monotone Hurwitz polynomial has only simple negative zeros
after dropping its factor $`t`$. If the length criterion holds for it
and for the polynomial obtained by increasing any part by one (same
genus), then the two polynomials strictly interlace after dropping $`t`$.
Thus the known fixed-degree asymptotic root picture is uniform in a
joint regime $`g\gg d\log d`$. This does not resolve small genus.

**Statement (conventions).** Here $`\log`$ is the natural logarithm, $`n=\ell(\mu)`$, and the
polynomial is the connected deformed monotone Hurwitz number $`\vec H^t_{g,n}(\mu)`$ of
Coulter–Do–Moskovsky (arXiv:2308.04015, Definition 3.1: transitive monotone factorizations
of a fixed $`\sigma`$ of type $`\mu`$ into $`r=|\mu|+2g-2+n`$ transpositions, weighted by
$`t^{\text{hive number}}`$, divided by $`\mu_1\cdots\mu_n`$); the division does not affect roots.
**Theorem.** Let $`d\ge2`$, $`\mu\vdash d`$, $`g\ge0`$ with $`r\ge100d\log(10d)`$. Then
$`\vec H^t_{g,n}(\mu)`$ has degree $`d-1`$, a simple root at $`0`$ and $`d-2`$ simple negative
roots, one within each $`t`$-image of $`u\in(j/(d-1)-\varepsilon,\,j/(d-1)+\varepsilon)`$,
$`u=1/(1-t)`$, $`\varepsilon=1/(4d(d-1))`$, $`1\le j\le d-2`$. If moreover the profile
$`\mu+e_i`$ (one part increased by one, same $`g`$) satisfies $`r+1\ge100(d+1)\log(10(d+1))`$,
then $`\vec H^t_{g,n}(\mu)`$ interlaces $`\vec H^t_{g,n}(\mu+e_i)`$ in the sense of
Conjecture 3.14 (strictly, apart from the common root $`0`$). This is Conjectures 3.13 and 3.14
in the range $`r\ge100d\log(10d)`$ (for 3.14: both thresholds), uniformly in $`d`$.

## Disconnected and connected generating series
Work with counts for one fixed permutation instead of the positive
normalization by cycle lengths in the source. In the group algebra the
generating series for all monotone factorizations is

```math
\prod_{b=1}^{d}\frac{1+(t-1)zJ_b}{1-zJ_b},
\qquad J_b=\sum_{a<b}(a\,b).
```

Each maximal letter $`b`$ contributes one factor $`t`$ exactly if used;
the powers of $`z`$ track length. By the content eigenvalues of
Jucys–Murphy elements the product is central, and the coefficient at
a fixed permutation of type $`\mu`$ is

```math
Q_\mu(z,t)=\sum_{\lambda\vdash d}
\frac{f^\lambda\chi^\lambda(\mu)}{d!}
\prod_{c\in \mathrm{content}(\lambda)}
\frac{1+(t-1)cz}{1-cz}.
```

The absolute weights in this sum have total at most 1, since
$`|\chi^\lambda|\le f^\lambda`$ and $`\sum(f^\lambda)^2=d!`$.

The connected series $`H_\mu`$ is the corresponding cumulant:
sum over set partitions $`\pi`$ of the actual cycles of the target
permutation, using coefficient $`(-1)^{|\pi|-1}(|\pi|-1)!`$
and product of $`Q`$'s for the profiles in the blocks.
Indeed each component is a union of permutation cycles, and
its factorization sequences interleave uniquely by largest entry
(different components have disjoint largest-entry labels).
Increasing relabeling leaves the count unchanged. Möbius inversion
on the cycle set partitions isolates the one-component count.

Write $`D=d-1`$, $`u=1/(1-t)`$. The leading poles are at $`z=\pm1/D`$.
The positive one occurs only in the full row representation with
weight $`1/d!`$, and the negative only in the full column
representation with weight $`\mathrm{sgn}(\mu)/d!`$.
For parity-consistent $`r`$ these two coefficients add. The resulting
leading term in $`[z^r]H_\mu`$ is

```math
\frac{2D^r}{d!}\,\mathcal A_D(t),\qquad
\mathcal A_C(t)
=t\,u^{-(C-1)}
\frac{\prod_{i=1}^{C-1}(Cu-i)}{(C-1)!}.
```

This is the prior limiting polynomial of Accadia–Lewański–Ruzza;
the new ingredient below is a split contour and near-pole bound
uniform as the degree grows.

## Uniform comparison at separating sample points
Assume $`D\ge2`$, and use
$`u=j/D\pm1/(4D(D+1))`$, $`1\le j<D`$; $`t=1-1/u<0`$.
At these points $`1/u\le2D`$, $`|t|\ge1/(2D)`$, and

```math
\left|2\mathcal A_D(t)/d!\right|\ge(8d^3)^{-d}.
```

Indeed $`Du`$ stays at least $`1/(4(D+1))`$ from each relevant
integer, $`u^{-(D-1)}\ge1`$, and the factorial bounds suffice.

Let $`h=\lfloor D/2\rfloor+1/2`$ and move the coefficient contour
to $`|z|=1/h`$. The crossed poles other than the leading pair
are $`\pm1/C`$ with integers $`h<C<D`$. They are simple in each
product term: a content of absolute value $`C>D/2`$ is only in the
first row or first column of its component's shape, and only one
component can be large enough. A positive pole has its contents
$`1,2,\ldots,C`$ in that row. Removing the pole gives the factor
$`\mathcal A_C(t)`$; the remaining at most $`\Delta=D-C`$ boxes
contribute factors with denominator modulus at least $`1/C`$
and numerator modulus at most $`1+4D`$, so their product is bounded
by $`(8d^2)^\Delta`$. The negative pole has the same bound after
transposition and changing the sign of $`z`$.

For the ratio $`|\mathcal A_C/\mathcal A_D|`$, write $`y=Du`$ and
note $`Cu=y-\Delta u`$ with $`0\le\Delta u\le\Delta`$.
For $`1\le i<C`$, the absolute product ratio of the two factors
is at most $`1+\Delta/|y-i|`$. The $`i=j`$ factor, if present, is
at most $`1+4d\Delta`$. The sum of $`1/|y-i|`$ over all other
indices is at most $`4\log(2d)`$ by the harmonic sum; multiplying
bounds using $`1+x\le e^x`$ gives at most $`(10d)^{6\Delta}`$.
The missing denominator factors each have modulus at least
$`1/(4d)`$, and the factorial ratio is at most $`d^\Delta`$.
Thus the entire ratio is at most $`(10d)^{8\Delta}`$
(the factor $`u^\Delta`$ only decreases it).

For completeness the number and character weights of near-pole
terms do not spoil that deficit dependence. The unique component
carrying the pole has size $`s\ge C+1`$, so $`q=d-s\le\Delta`$.
There are at most $`(2d)^{2\Delta}`$ choices of the cycles outside
it (choose at most $`\Delta`$ out of at most $`d`$), at most
$`d^\Delta`$ ways to partition those outside cycles, and each
Möbius coefficient has modulus at most $`d^\Delta`$.
For the large component, at most $`\Delta`$ boxes lie outside its
long first row. There are at most $`4^\Delta`$ shapes and their
standard-tableau counts are at most $`d^\Delta`$ (choose and order
the off-row entries; remaining entries increase along the row).
The same bound for the first column follows by transposition.
Therefore its $`f^\lambda|\chi^\lambda|`$ is at most $`d^{2\Delta}`$;
relative to the full leading coefficient the normalization costs
at most $`d!/s!\le d^\Delta`$. For all smaller components the
absolute normalized character weights sum to at most 1 separately.
Combining these bounds, including the pair of poles, bounds the
near-pole error divided by the leading term by

```math
\sum_{\Delta\ge1}(10d)^{24\Delta}e^{-r\Delta/D}.
```

This is less than $`1/4`$ for the asserted length bound.

On the moved circle every content denominator has modulus at least
$`1/(2D)`$, because $`h`$ is a half-integer, and every numerator
has modulus at most $`7D`$ since $`D/h\le3`$.
Using the absolute character-weight bound and at most
$`d^d`$ cycle partitions with coefficients at most $`d^d`$, the
contour error is bounded by
$`h^r(14d^4)^d`$.
Relative to the leading term this is at most
$`(112d^7)^d(3/4)^r<1/4`$ at the same length threshold.
All coefficients are therefore dominated in sign by the leading
term at the two samples around each limiting root.

There are exactly $`D-1`$ nonzero roots: each sample interval yields
a negative root, $`t=0`$ is also a root, and the degree is at most
$`D`$ because at most $`D`$ distinct larger letters can be used.
All are simple. For consecutive degrees the normalized grids
$`j/D`$ and $`i/(D+1)`$ strictly alternate; distinct cross-grid
points are spaced by at least $`1/(D(D+1))`$, so the much smaller
sample intervals preserve this order. The map $`t=1-1/u`$ is
increasing, proving strict interlacing except the common zero $`t=0`$.
Degree 2 is immediate from the unique transposition.

## Prior work and what is new

- **Source.** X. Coulter, N. Do, E. Moskovsky, *Integration on complex Grassmannians,
  deformed monotone Hurwitz numbers, and interlacing phenomena*,
  [arXiv:2308.04015](https://arxiv.org/abs/2308.04015), Canad. J. Math. (2025):
  Definition 3.1, Proposition 3.9 (degree $`|\mu|-1`$, no constant term), Conjectures 3.13
  (real-rootedness), 3.14 (interlacing) and 3.15 (limits of the roots as $`g\to\infty`$,
  which are the points $`u=j/D`$ used above). They prove the cases $`(g,n)=(0,1),(1,1)`$.
  Coulter–Do, [arXiv:2506.04002](https://arxiv.org/abs/2506.04002) (2025), extend the
  conjectures to a two-parameter family and still state them as open.
- **Leading large-genus term.** The deformed monotone numbers are the hypergeometric
  Hurwitz numbers with weight $`G(z)=(1+(t-1)z)/(1-z)`$, one strictly and one weakly
  monotone block in the framework (1.21) of Accadia–Lewański–Ruzza,
  [arXiv:2604.12880](https://arxiv.org/abs/2604.12880) (2026), which gives large-genus
  asymptotics for fixed degree; that paper does not mention deformed monotone numbers or
  their roots. The Evidence Press release *How the zeros of deformed monotone Hurwitz
  polynomials approach their limits* (anonymous, AI-assisted, unrefereed, 26 Nov 2026)
  states that the limits and real zeros at very high genus for fixed $`d`$ follow from the
  ALR leading term, proves a direction-of-approach statement for $`r\ge200d^2\log(20d)`$
  (fixed-degree analysis) and lists the joint regime as open.
- **What this writeup adds.** An explicit threshold $`r\ge100d\log(10d)`$, uniform in the
  degree, for real-rootedness and interlacing, obtained by a contour shift to
  $`|z|=1/(\lfloor D/2\rfloor+\tfrac12)`$ with a combinatorial bound on the near-leading poles.
  The content-product formula and the leading residue are standard; the conjectures for
  small genus remain open.

## Novelty and replay
The leading term and qualitative eventual real-rootedness are prior
([Accadia–Lewański–Ruzza](https://arxiv.org/abs/2604.12880)).
[Evidence Press's root-motion work](https://www.evidencepress.org/releases/deformed-monotone-hurwitz-root-motion/)
has finer fixed-degree expansions, an $`O(d^2\log d)`$ sufficient
length for strict monotone approach, and exact all-genus certificates
through degree 10. Our comparison only locates/interlaces roots, not
monotone approach; the candidate new contribution is a uniform
$`O(d\log d)`$ length bound for both published assertions.
Checks include a separate exact construction of the connected
polynomials by contents and a low-degree finite screen. The full
conjectures are not counted as solved.

## Reproducibility

No computation is needed by the proof (SANITY-ONLY). From the repository root, with
`numpy` and `sympy`:
- `python3 partials/wave-16-6-monotone-hurwitz-uniform-genus/checks/replay_hurwitz_uniform_bounds.py`
  (about 7 s). Expected: `702 exact leading-term samples, 20884 near-pole ratios and 7021 disjoint alternating bracket tests`
  and `258 direct transitive factorization coefficient tests`. It checks, in exact rational
  arithmetic, the leading-term lower bound and the ratio bound $`|\mathcal A_C/\mathcal A_D|\le(10d)^{8\Delta}`$
  at three sample brackets for each $`3\le d\le120`$, the bracket alternation, and the
  content-product/cumulant formula against brute-force enumeration for $`d\le4`$, $`r\le6`$.
- `python3 partials/wave-16-6-monotone-hurwitz-uniform-genus/checks/scan_monotone_hurwitz.py`
  (about 2 s). Expected last line `12 4911`: real-rootedness (and a positive-mix proxy for
  interlacing) of the exact polynomials for $`d\le12`$, $`g\le22`$, $`r\le48`$.
