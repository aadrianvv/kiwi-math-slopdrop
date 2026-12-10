> **ID:** `Wave 54.7` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [Buck et al. (2023), Flattened Stirling Permutations (arXiv:2306.13034)](https://arxiv.org/abs/2306.13034)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/flattened_equal_runs.py`](checks/flattened_equal_runs.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Source corrected to Buck et al. arXiv:2306.13034 / INTEGERS p. 18 (fixing earlier mangled ID). Two-run case is prior; retained scope is general equal-length product/recurrence.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# 54.07 | Product formula for equal-length flattened Stirling runs

**Theorem.** Let $`d\mid n`$ and $`L=n/d`$. The number of flattened
Stirling permutations of order $`n`$ with $`d`$ equal runs is

```math
\boxed{\displaystyle
\prod_{q=1}^{d-1}\left(\binom{(q+1)L-1}{L-1}-1\right).}
```

The product is one if $`d=1`$. This answers
[Buck–Elder–Figueroa–Harris–Harry–Simpson, Open Problem 3](https://math.colgate.edu/~integers/y104/y104.pdf#page=18).
The printed “length $`n/d`$” is a typo: these words have length
$`2n`$, and the question immediately refers to the authors'
two-run example of length $`n`$ per run. Literally $`d`$ runs of
length $`n/d`$ cannot consume the word; we solve the intended
equal-length condition $`2n/d`$.
We also obtain an exact recurrence for any run-length composition,
including odd equal runs whenever $`d\mid 2n`$. That is not counted
separately.

## Colored blocks and parity

Use Shankar's published [Theorem 29 and §3](https://arxiv.org/html/2307.07730#S3),
or the equivalent type-B bijection of the source. Blocks are ordered
by their least labels. A block with least label $`b`$ has two other
types of labels, $`P`$ (before the first $`b`$) and $`I`$ (inside
the two copies of $`b`$), and spells

```math
P^{(2)}\,b\,I^{(2)}\,b,
```

where the superscript doubles each letter separately in increasing
order. The first block has $`P`$ empty. The block boundary is an
ascent because the old block ends in its minimum, smaller than
every letter of the next block. Within a block a descent occurs
immediately after the $`P^{(2)}`$ subword if $`P\ne\varnothing`$,
and immediately after $`I^{(2)}`$ if $`I\ne\varnothing`$.

Suppose all run lengths are even. If any $`I`$ is nonempty,
take the first such block. Everything before its internal
descent is a succession of doubled letters, except the initial
copy of its minimum. Since the previous descent, if any, ended
at the end of a doubled letter, the run ending at this internal
descent has odd length (it includes this one single minimum and
only doubled letters otherwise). This contradicts the hypothesis.
Therefore every block has $`I=\varnothing`$, so the entire
Stirling permutation is a doubled word with no split letters.
This establishes the reduction to ordinary units throughout,
not just a sufficient construction.

## Counting successive run boundaries

Let the desired even run lengths in ordinary units be
$`L_1,\ldots,L_d`$, where all $`L_j\ge1`$ and their sum is $`n`$.
The first block is the singleton with minimum 1. At entry to
run $`j`$, its opening minimum has already been consumed.
Before the next descent there are $`e`$ singleton blocks
followed by the $`p`$-letter prefix $`P`$ of a nonsingleton
block. The descent is from this prefix to its own block
minimum, which is the first letter of run $`j+1`$.
Thus $`p=L_j-1-e\ge1`$. Each singleton is forced: it is the
smallest unused label. The nonsingleton block must use the
smallest remaining label as minimum, and choose its $`p`$ prefix
labels from the remaining larger labels. If $`R_j=\sum_{i>j}L_i`$,
their number at this stage is $`R_j+p-1`$.
They can be chosen in $`\binom{R_j+p-1}{p}`$ ways. Once those
choices are made, the number of possibilities for the tail
depends only on how many labels remain, as everything respects
their relative order. The last run is entirely forced singleton
blocks after its opening minimum. The run-$`j`$ factor is therefore

```math
\sum_{p=1}^{L_j-1}\binom{R_j+p-1}{p}
=\binom{R_j+L_j-1}{L_j-1}-1 \qquad (j<d).
```

Taking $`L_j=L`$ gives the displayed formula.

In particular for even $`n`$ the **two** equal, maximal runs count
is $`\binom{n-1}{(n-2)/2}-1`$. The [earlier preprint’s two-run expression](https://arxiv.org/html/2306.13034v1) in
that parity omits the subtraction; the extra word is the completely
increasing word, which has one run and cannot be split by a descent.
For odd $`n`$ its separate two-run formula agrees with the general
recurrence below. This correction is part of the same result.

## Recurrence for arbitrary prescribed lengths

Maintain a quadruple consisting of the remaining label count $`N`$,
current run index $`j`$, its current length $`t`$, and whether
the first block has been written. The available label set
itself is irrelevant by order preservation. Start at $`N=n`$,
$`j=1,t=0`$ before the first block; when $`N=0`$ accept just when
$`j=d`$ and $`t`$ equals the last length. With $`N>0`$, choose
nonnegative $`p,i`$ with $`p+i<N`$ (require $`p=0`$ for the first
block). Its minimum label is forced, and it contributes
$`\binom{N-1}{p+i}\binom{p+i}{p}`$ choices. Add $`2p`$ to $`t`$
and close the current run if $`p>0`$; add $`1+2i`$ to the current
run and close it if $`i>0`$; then add one to the current run.
Closing requires that $`t`$ matches the designated length,
increments $`j`$ and resets $`t=0`$. Reject a branch that creates
more than $`d`$ runs or exceeds a designated length. Continue
with $`N-p-i-1`$ labels. This weighted recurrence is exact by the
bijection and runs in polynomially many integer operations.

**Novelty boundary.** Shankar proves the total and run-number
enumeration and supplies the colored-block bijection, not the
equal-length problem (the source explicitly records that Open
Problem 3 is the exception). The new step isolates even lengths
and factors the boundary count. Source-ID, title, exact-problem,
public proof-repository and local archive checks found no prior
equal-length product.
