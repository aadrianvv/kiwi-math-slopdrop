> **ID:** `Wave 12.5` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [Kauers–Koutschan, J. Integer Seq. 26 (2023), 23.4.5, Conj. 11](https://arxiv.org/pdf/2303.02793#page=25)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-12-5.md)

---

# Exact enumeration of the size-five equal-line-sum triangular arrays

**Result.** [Kauers–Koutschan (2023), Conjecture 11](https://arxiv.org/pdf/2303.02793#page=25)
is false literally as printed: its argument is shifted by one
relative to the bound on entries, and the final constant 19496
should be **19469**. With both corrections its quasipolynomial is
true. The [OEIS entry](https://oeis.org/A195806/internal) already
lists the correct *conjectural* residue-polynomial version with
its proper offset. This note proves that version, not priority
for the coefficients themselves.

Let $`N\ge0`$ be the actual maximum entry. The ordinary generating
function indexed by $`N`$ is

```math
\frac{1+13t+59t^2+212t^3+471t^4+753t^5+882t^6+
753t^7+471t^8+212t^9+59t^{10}+13t^{11}+t^{12}}
{(1-t)^7(1+t)(1+t+t^2)^3}.
```

It starts $`1,16,105,496,1759,5052,12469,\ldots`$.
The published polynomial uses argument $`n=N-1`$.
With that convention and the other coefficients unchanged,
the printed last-residue value at $`n=5`$ would be
$`12469+1/48`$, not an integer. The corrected value is 12469.

## Reduction to three symmetric entries

Name the non-corner entries row by row as $`(a,b)`$,
$`(c,d,e)`$, $`(f,g,h,i)`$, and $`(j,k,l)`$. The source's
four chained equalities are exactly

```math
a+b=f+j=i+l,\quad
c+d+e=c+g+k=e+h+k,
```

```math
f+g+h+i=b+d+g+j=a+d+h+l,\qquad
a+c+f=j+k+l=b+e+i.
```

Write $`m=(c+e+k)/3`$, $`\alpha=m-c`$, $`\beta=m-e`$.
Solving gives

```math
f=b+\alpha,\quad i=a+\beta,\quad j=a-\alpha,\quad l=b-\beta,
\qquad g=d+e-k,\quad h=d+c-k .
```

These substitutions satisfy all four equations identically,
so this parameterization is both necessary and sufficient.
With $`a,b,c,d,e,k`$ integers, integrality of all entries is
equivalent to $`c+e+k\equiv0\pmod3`$.

For fixed $`c,e,k\in[0,N]`$, the choices of $`d`$ number
$`N+1-\big(\max(c,e,k)-\min(c,e,k)\big)`$:
this is the common intersection of the three allowed integer
intervals for $`d,d+e-k,d+c-k`$.
For $`a`$, the shifts are $`0,\beta,-\alpha`$; for $`b`$ they
are the negatives of the same three shifts. The span of these
shifts is the maximum of the three pairwise absolute differences
$`|\alpha|,|\beta|,|\alpha+\beta|`$, hence
$`\max(|c-m|,|e-m|,|k-m|)`$. The choices of $`a,b`$ are
independent and both number $`N+1`$ minus this span.

## Sum all ranges at once

Sort the triple $`c,e,k`$, with consecutive gaps $`p,q`$.
The answer depends only on the unordered triple; the condition is
$`p\equiv q\pmod3`$. Swapping the two gaps leaves the pair of
weights unchanged, so take the larger gap $`q+3r`$ and the smaller
gap $`q`$, where $`q,r\ge0`$. The range is $`2q+3r`$, and the
largest deviation from the mean is $`q+2r`$. Set
$`\ell=N-2q-3r\ge0`$. The number of allowed translations of the
sorted triple is $`\ell+1`$, also the number of choices of $`d`$.
The $`a,b`$ contribution is $`(\ell+q+r+1)^2`$.
Including the possible gap exchange and all permutations of the
sorted triple, its multiplicity $`\mu(q,r)`$ is 12 when both
indices are positive, 6 when exactly one is positive, and 1 at
the origin. Thus the generating function is exactly

```math
\sum_{\ell,q,r\ge0}
\mu(q,r)(\ell+1)^2(\ell+q+r+1)^2 t^{\ell+2q+3r}.
```

For an explicit simplification, put

```math
\Phi(u,v)=1+\frac{6u}{1-u}+\frac{6v}{1-v}
+\frac{12uv}{(1-u)(1-v)},\quad
E=u\partial_u+v\partial_v,\quad
S_j(t)=\sum_{\ell\ge0}(\ell+1)^j t^\ell .
```

Expand the square and sum the geometric series to obtain

```math
G(t)=\left[S_4(t)\Phi+2S_3(t)E\Phi+S_2(t)E^2\Phi\right]_
{u=t^2,\ v=t^3}.
```

The displayed rational function follows by combining these
fractions, using $`S_j=(t\partial_t+1)^j/(1-t)`$.
The reduced denominator contains both the order-two and
order-three cyclotomic factors, so the exact quasiperiod is six.

**All-index comparison with the conjecture.** Put
$`H(t)=(G(t)-1)/t`$, which starts with the OEIS term at cap 1.
The product $`(1-t^6)^7H(t)`$ is a polynomial of degree <42,
by the exact rational expression. The corrected conjectural
residue polynomials also give a numerator of degree <42 under
the same multiplication, by seventh differences in their six
residue classes. Exact comparison of all 42 numerator coefficients
establishes identity, not just agreement through 42 sample caps.
The replay (below) also enumerates the original twelve-entry arrays directly
at caps 0,1,2. Targeted searches found the conjectural OEIS formulas
and a proof of the neighboring A216940 result, but no proof of
A195806. Priority is not certified.

## Prior work and what is new

The sequence is OEIS A195806 (R. H. Hardin, terms for caps 1 to 32). Kauers and Koutschan
(arXiv:2303.02793; J. Integer Seq. 26 (2023), Article 23.4.5, §5.1) guessed the
quasipolynomial (Conjecture 11) and proved that the sequence is a quasipolynomial, hence
D-finite (Theorem 13), by the general partition-analysis argument; they could not complete the
explicit computation. The OEIS entry records their conjectured recurrence and a conjectured
residue-class form (contributed by Kauers and Koutschan, 1 March 2023) whose values already
agree with the corrected constant 19469 and the offset used here. Both printed versions of the
paper (arXiv v2 and the journal PDF) have the constant 19496 and state entries in
$`\{0,\ldots,n\}`$ while the formula's $`n=0`$ value is the cap-1 count 16.

What this note adds: a proof of the explicit formula — the reduction to three entries, the
closed triple sum and the rational generating function — and hence a proof of the conjectured
quasipolynomial with the two corrections. No earlier proof was found in the review's searches.

## Reproducibility

`python3 checks/check_triangular_arrays.py` (pure Python 3, exact arithmetic, about 4 s)
enumerates the original arrays directly for caps 0, 1, 2; checks that the source's system has
rank 6 with six free entries and counts by those for caps up to 10; checks that the triple
sum equals the displayed rational function (81 coefficients, enough to force identity of the
two rational functions, see the script's docstring); and checks the corrected quasipolynomial
against the rational function for caps 1 to 42, which proves equality for all caps because
both are quasipolynomials of period 6 and degree at most 6. It also matches the 29 OEIS data
terms. The comparison of step 4 and the identity of step 3 are the computations the final
claim rests on (`THEOREM-CRITICAL`); the direct enumeration is a sanity check.
