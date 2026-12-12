> **ID:** `Wave 46.2` · **Category:** Partial Theorem
> **Field:** Algebra and coding · **Source Year:** 2021
> **Target / Source:** [MathOverflow 389817](https://mathoverflow.net/q/389817)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Uniform all-coset/all-order rate threshold beyond 2022 constrained subcodes and 2023 coset/sampling. Counting identity: Rameshwar–Kashyap (arXiv:2301.05098, Thm III.1); weight bound: Samorodnitsky–Sberlo (Prop 1.3).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-46-2.md)

---

# High-rate Reed–Muller codes: the no-consecutive-ones count in every coset

**Substantial partial to [Arvind Rameshwar, MathOverflow 389817](https://mathoverflow.net/questions/389817/on-the-number-of-reed-muller-codewords-with-no-consecutive-ones?r=31) (2021).** Fix a sequence of RM codes $`C_m=\mathrm{RM}(m,r_m)`$ of length $`N=2^m`$, and put $`D_m=N-\dim C_m`$. Write $`F_j`$ for Fibonacci numbers with $`F_0=0,F_1=1`$, and $`\varphi=(1+\sqrt 5)/2`$. If the limit inferior of the rates $`\dim(C_m)/N`$ exceeds

```math
\varphi^{-1/(2\ln 2)} = 0.7067198\ldots ,
```

then the no-consecutive-ones count in **every coset**, uniformly over all orderings of the coordinates, is

```math
\frac{F_{N+2}}{2^{D_m}}\bigl(1+O(e^{-c\,2^{r_m+1}})\bigr)
```

for a constant $`c>0`$ depending on the rate margin. Full codes have zero correction. This is a relative asymptotic with the leading constant, not just an exponential-rate lower bound. The exact general finite enumeration and rates below this threshold are not claimed. A Gray ordering is a special case, and the result does not assume the standard reflected ordering.

**Statement (quantifiers).** Let $`r_m`$ be any sequence with
$`\liminf_m \dim\mathrm{RM}(m,r_m)/2^m>\varphi^{-1/(2\ln 2)}`$. There are
$`c>0`$, $`K<\infty`$ and $`m_0`$ (depending only on the sequence) such that
for every $`m\ge m_0`$, every bijection $`\pi`$ from $`\mathbb F_2^m`$ to the
positions $`1,\ldots,N`$ and every $`y\in\{0,1\}^N`$, the number $`Z`$ of
$`x\in y+C_m`$ (coordinates ordered by $`\pi`$) with $`x_ix_{i+1}=0`$ for all
$`1\le i<N`$ satisfies $`|Z\,2^{D_m}/F_{N+2}-1|\le K e^{-c\,2^{r_m+1}}`$.
The source asks how many codewords of $`\mathrm{RM}(m,r)`$ itself (the
coset $`y=0`$, Gray ordering) have no two consecutive ones, and for
lower-bound techniques; this answers it asymptotically, with the leading
constant, for rates above $`0.7067198\ldots`$ only.

## Sign cancellation for the Fibonacci constraint

For $`w\in\{0,1\}^N`$ let

```math
S(w)=\sum_{x\text{ with no consecutive ones}}(-1)^{w\cdot x}.
```

Write $`T=\begin{pmatrix}1&1\\1&0\end{pmatrix}`$, $`D=\mathrm{diag}(1,-1)`$, and $`\mathbf e=(1,1)^{\mathsf T}`$. The exact transfer expression is

```math
S(w)=\mathbf e^{\mathsf T}D^{w_1}T D^{w_2}T\cdots T D^{w_N}\mathbf e.
```

Use the Euclidean operator norm. We have $`\|T\|=\varphi`$, $`\|TDT\|=\varphi`$, and $`TDTDT=\mathrm{diag}(-1,1)`$, of norm 1. Thus a block centered on an isolated marked index saves one factor $`\varphi`$ compared to bounding its two $`T`$ factors separately; a block centered on two consecutive marked indices saves three factors compared to its three $`T`$ factors separately.

Inside the indices $`2,\ldots,N-1`$, partition each maximal consecutive run of ones into consecutive triples and a tail of length 0, 1 or 2. In each triple take the two-mark block covering the first two positions and leave the third unused. Use a single block on the tail of length 1 and a two-mark block on the tail of length 2. These blocks have disjoint transfer factors: an unused marked position separates consecutive triple blocks, and at least one unmarked position separates maximal runs. A triple saves three factors, and a tail saves at least its length. Hence with $`s=|w|`$,

```math
|S(w)|\le 2\varphi^{\,N-1-(s-2)}
\le 2\varphi F_{N+2}\varphi^{-s}.
```

The end positions were safely discarded in the savings count; small $`N`$ obeys the same bound directly. Here $`F_{N+2}\ge\varphi^N`$ follows by induction from the first two values. In particular the decay depends only on the Hamming weight, not its arrangement.

## Uniform coset estimate

For any binary linear code $`C`$ of length $`N`$ and codimension $`D_C`$ and any word $`y`$, character orthogonality gives the exact count

```math
|(y+C)\cap\{x:\ x_i x_{i+1}=0\}|
=2^{-D_C}\sum_{w\in C^\perp}(-1)^{w\cdot y} S(w).
```

Its relative error from $`2^{-D_C}F_{N+2}`$ is at most

```math
2\varphi\sum_{w\in C^\perp\setminus\{0\}}\varphi^{-|w|}.
```

This is already an ordering-independent estimate for arbitrary linear codes. For example, using only the number of dual words and their minimum distance $`\delta_\perp`$ gives error at most $`2\varphi\,2^{D_C}\varphi^{-\delta_\perp}`$.

For RM, apply the first part of [Samorodnitsky–Sberlo, Proposition 1.3](https://arxiv.org/abs/2008.07236) to an RM family with rate tending to a fixed $`q`$ strictly between $`\limsup D_m/N`$ and $`1-\varphi^{-1/(2\ln 2)}`$. Such a family exists: the RM rates are binomial distribution functions and their largest jump is $`O(m^{-1/2})`$. Its code contains $`C_m^\perp=\mathrm{RM}(m,m-r_m-1)`$ eventually, by degree nesting. Its level-$`s`$ weight count is bounded by $`K(1-q_m^*)^{-2\ln 2\cdot s}`$ with $`q_m^*\to q`$, uniformly in $`s`$. Thus there is $`\eta<1`$ for which its level-$`s`$ count times $`\varphi^{-s}`$ is at most $`K\eta^s`$ for all large $`m`$. In the actual dual the first possible positive weight is the standard RM minimum $`2^{r_m+1}`$. Summing the geometric series from that weight finishes the claimed estimate, with $`c=-\ln\eta>0`$. Permuting the coordinates does not change any dual weight parameter, and the bound is independent of $`y`$.

## Prior work and what is new

- **Counting identity.** The dual-code formula in the uniform coset estimate
  is V. A. Rameshwar and N. Kashyap, *Estimating the sizes of binary
  error-correcting constrained codes*,
  [arXiv:2301.05098](https://arxiv.org/abs/2301.05098), Theorem III.1, who
  apply it to the $`(d,\infty)`$-RLL constraint with a recurrence for its
  Fourier coefficients (Lemma IV.5) and tabulate exact counts for small
  codes (Table V, e.g. 83 for RM(4,2)); they give no asymptotic estimate.
- **RM weight distribution.** A. Samorodnitsky and O. Sberlo, *On codes
  decoding a constant fraction of errors on the BSC*,
  [arXiv:2008.07236](https://arxiv.org/abs/2008.07236), Proposition 1.3
  (first claim): an RM code of rate $`R`$ has $`a_i\le O((1-R^*)^{-2\ln2\cdot i})`$
  for all $`i`$, with $`|R^*-R|=o(1)`$. Weight-distribution bounds of this kind
  were also used by Rameshwar–Kashyap for rate upper bounds.
- **Rates of RLL subcodes of RM codes.** Rameshwar–Kashyap,
  [arXiv:2211.05513](https://arxiv.org/abs/2211.05513) prove for the lexicographic ordering that RM codes of rate $`R`$
  contain (non-linear) $`(1,\infty)`$-RLL subcodes of rate
  $`\max(0,R-3/8)`$ (Theorem III.2) and, for a canonical sequence, the upper
  bound $`\min(7R/8,\kappa_1)`$ with $`\kappa_1=\log_2\varphi`$ (Theorem III.4).
  For a sequence with rate tending to $`R>0.7067198`$, the estimate above
  gives the exact exponent $`\lim N^{-1}\log_2 Z=R-(1-\kappa_1)`$ in every
  coset and every ordering. Rameshwar–Jain–Kashyap,
  [arXiv:2309.08907](https://arxiv.org/abs/2309.08907), give
  sampling-based numerical estimates. Fibonacci count, MacWilliams-type
  duality and the RM minimum distance are standard.

**What is new here** (no earlier match located; not a priority
certification): the arrangement-independent bound
$`|S(w)|\le 2\varphi F_{N+2}\varphi^{-|w|}`$ on every Fourier coefficient of the
no-consecutive-ones set (via the norms of $`T`$, $`TDT`$, $`TDTDT`$), and its
combination with the two cited ingredients into the relative all-coset,
all-ordering asymptotic above rate $`\varphi^{-1/(2\ln2)}`$. Exact finite counts
and rates at or below the threshold remain open.

## Reproducibility

No computation is used or bundled (**NONE**). (During the 2026-12 review
the bound $`|S(w)|\le2\varphi^{N+1-|w|}`$ was checked by exhaustive transfer
evaluation for all $`w`$ with $`N\le16`$; the largest ratio was $`0.382`$.)
