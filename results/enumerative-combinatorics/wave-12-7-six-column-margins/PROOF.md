> **ID:** `Wave 12.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [OEIS A172572, Kotesovec](https://oeis.org/A172572)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** Kotesovec's asymptotic (with the first correction) by a lattice Edgeworth expansion; no earlier proof found. The congruence part is known in stronger form: Bala's full congruence mod p^(2r), hence a(p) ≡ 90 (mod p²), is proved in O. Roland and Codex, *Two congruences for binary matrices with six columns* (public manuscript, 29 Nov 2026) and in a Lean proof merged 2 Dec 2026 (see Prior work).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-12-7.md)

---

# Balanced binary arrays: asymptotic with its first correction

Let $`a(n)`$ count $`3n\times 6`$ binary matrices with each row
sum 2 and each column sum n ([OEIS A172572](https://oeis.org/A172572)).
We prove Kotesovec's 2023 asymptotic conjecture, with the first relative correction:

```math
a(n)=\frac{\sqrt3\,5^{5/2}}{128\pi^{5/2}}\,
\frac{15^{3n}}{n^{5/2}}\!
\left(1-\frac{145}{288n}+O(n^{-2})\right).
```

Here $`a(n)`$ is indexed from $`n=1`$ as in OEIS, and $`O(n^{-2})`$ is as $`n\to\infty`$. Bala’s congruences are prior work, not part of the ranked theorem.

## Asymptotic, including the first correction

More generally use $`m`$ columns, k ones per row with $`0<k<m`$,
and $`T`$ rows, with $`Tk/m`$ integral. Put $`d=m-1`$.
An independent uniform k-subset in each row gives the count as
$`\binom mk^T`$ times the central probability for the first d
column sums. Their single-row covariance is
$`\Sigma=C(I-J/m)`$ with $`J`$ the all-ones matrix and
$`C=k(m-k)/(m(m-1))`$; hence $`\det\Sigma=C^d/m`$.
Differences of row vectors generate the full lattice in the
first d coordinates: swap an included column for the last column
while holding the remaining $`k-1`$ choices fixed. Fourier
inversion therefore has a unique maximal-modulus point on
the torus, at zero.

For centered projected row $`Y`$, write $`\kappa_j(z)`$ for
the jth cumulant of $`z^\top Y`$. Scale the Fourier variable by
$`T^{-1/2}`$. The leading integrand is
$`e^{-z^\top\Sigma z/2}`$, and its relative order-$`T^{-1}`$
term is $`\kappa_4(z)/24-\kappa_3(z)^2/72`$.
Odd terms integrate to zero. To justify the error $`O(T^{-2})`$
relative to the leading Gaussian integral, outside a fixed
neighborhood the integrand is exponentially small, and after
scaling the region $`\|z\|>T^{1/30}`$ inside that neighborhood
has a Gaussian tail. Inside this ball expand the log-characteristic
function through degree five and the exponential through order
$`T^{-3/2}`$. The discarded terms are bounded by $`T^{-2}`$
times a fixed polynomial in $`\|z\|`$ under a Gaussian envelope;
the terms at $`T^{-1/2}`$ and $`T^{-3/2}`$ are odd.

Let $`Z`$ be Gaussian with covariance $`\Sigma^{-1}`$, and
take independent centered rows $`Y,Y'`$.
The fixed-size row condition gives $`Y^\top\Sigma^{-1}Y=d`$.
The bilinear $`U=Y^\top\Sigma^{-1}Y'`$ is
$`(J_0-k^2/m)/C`$, where $`J_0`$ is the intersection size
of two independent k-subsets. This follows by restoring the
omitted coordinate as minus the sum of the others.
Gaussian moments give

```math
\mathbb E\kappa_4(Z)=3d^2-3d(d+2)=-6d,\qquad
\mathbb E\kappa_3(Z)^2=9d^2\mathbb EU+6\mathbb EU^3=6\mathbb EU^3.
```

Thus the general central probability is

```math
\frac{\sqrt m}{(2\pi TC)^{d/2}}
\left(1+\frac{-d/4-\mathbb EU^3/12}{T}+O(T^{-2})\right).
```

For $`m=6,k=2`$, $`J_0=0,1,2`$ with probabilities
$`6/15,8/15,1/15`$, and $`U=-5/2,5/4,5`$.
Hence $`\mathbb EU^3=25/8`$ and the correction per T is
$`-145/96`$; taking $`T=3n`$ gives the displayed formula.

## Prior work and what is new

- **Source.** OEIS [A172572](https://oeis.org/A172572): V. Kotesovec's conjecture (26 Feb 2023) $`a(n)\sim3^{3n+1/2}5^{3n+5/2}/(128\pi^{5/2}n^{5/2})`$, based on C. Koutschan's conjectured order-3 recurrence (see Kauers–Koutschan, *Some D-finite and some possibly D-finite sequences in the OEIS*, J. Integer Seq. 26 (2023), Art. 23.4.5, §4.2, [arXiv:2303.02793](https://arxiv.org/abs/2303.02793)); P. Bala's conjectures (28 Oct 2024) $`a(p)\equiv90\pmod{p^2}`$ and $`a(np^r)\equiv a(np^{r-1})\pmod{p^{2r}}`$.
- **Congruences: known, in stronger form.** O. Roland and Codex, *Two congruences for binary matrices with six columns*, manuscript dated 29 Nov 2026 ([public GitHub commit a07a596](https://github.com/IntelligentRebel/open-math-agents/tree/a07a59606c1054102f9310278712e36904ec78f7/publications/roland-codex/bala-six-column-matrices), announced in [issue #81667 of lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/issues/81667), opened 29 Nov 2026), prove Bala's full congruence modulo $`p^{2r}`$ for all primes, hence $`a(p)\equiv90\pmod{p^2}`$ and the weaker modulus $`p^{r+1}`$ congruence, by Legendre valuations of the edge-multiplicity multinomials and a block-product congruence. A Lean proof of the recurrence and both congruences ([lefttosolve2/open-math-agents PR #123322](https://github.com/lefttosolve2/open-math-agents/pull/123322), opened 29 Nov, merged 2 Dec 2026; statement `OMA.S_oeis_a172572.main`) is also public.
- **Recurrence (not claimed here).** Proved in Lean in PR #123322 and in Z. He, *Gaussian moment certificates for two six-column array recurrences*, Zenodo [10.5281/zenodo.24807295](https://doi.org/10.5281/zenodo.24807295) (created 4 Dec 2026, 01:35 UTC). That note treats the same sequence and uses the same row-polynomial representation $`a(n)=[x_1^n\cdots x_6^n]e_2(x)^{3n}`$, but contains no asymptotic and no congruence.
- **Asymptotic.** The method is the classical lattice local limit theorem with its Edgeworth correction for sums of i.i.d. lattice vectors (e.g. Bhattacharya–Rao, *Normal Approximation and Asymptotic Expansions*, Wiley 1976, chapter on lattice distributions); applying it here with the explicit $`1/n`$ coefficient $`-145/288`$ is what this writeup adds. No earlier proof of Kotesovec's asymptotic was found (searches in the [review report](../../../review/reports/wave-12-7.md)).

## Reproducibility

The asymptotic proof uses no computation. [`checks/check_a172572.py`](checks/check_a172572.py) (Python 3 with `mpmath`) computes $`a(n)`$ exactly for $`n\le N`$ from $`a(n)=\frac{(3n)!}{(n!)^6}\mathbb E[\mathrm{He}_n(X)^6]`$ ($`X`$ standard Gaussian; cross-checked by brute force for $`n\le2`$), checks $`a(p)\equiv90\pmod{p^2}`$ and $`a(np^r)\equiv a(np^{r-1})`$ modulo $`p^{2r}`$ (hence $`p^{r+1}`$) for $`np^r\le N`$, and prints $`n^2(\text{ratio}-1+145/(288n))`$, which should stay bounded:

```
python3 checks/check_a172572.py 75
```

Expected (about 5 s): the congruence lines, and the last column $`0.1322, 0.1332, 0.1337, 0.1339, 0.1340`$ at $`n=5,10,20,40,75`$; the computed values agree with the OEIS b-file for $`n\le75`$. Role: SANITY-ONLY.
