> **ID:** `Wave 54.1` · **Category:** Partial Theorem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [MathOverflow 518449](https://mathoverflow.net/q/518449)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/semimagic_binary_balance.py`](checks/semimagic_binary_balance.py), [`checks/semimagic_linear_balance.py`](checks/semimagic_linear_balance.py), [`checks/semimagic_round_transport.py`](checks/semimagic_round_transport.py)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/54.01-linear-balance.md`](supporting/54.01-linear-balance.md), [`supporting/54.01-binary-balance.md`](supporting/54.01-binary-balance.md)
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-54-1.md)
> **Independent overlapping work.** There is partial overlap with M. Öztürk ([preprint "Permutation length of semimagic matrices modulo m"](https://github.com/MstfOztrk/semimagic-permutation-length)). The preprint gives the leading term and a quadratic modulus error; this entry improves the error to linear.

---

# Linear modulus error for semimagic permutation length

## Statement (verification campaign)

**Source.** Gerry Myerson's comment of 5 December 2026 (22:03 UTC) under
[MathOverflow 518449](https://mathoverflow.net/q/518449) (a question by M. Öztürk about the
modulus-3 case): "For $`n\times n`$ semi-magics modulo $`m`$, we have the easy upper bound
$`(m-1)n`$, and the harder question of finding a sharp upper bound." The question itself
concerns only $`m=3`$.

**Definitions.** For $`m\ge2`$, $`n\ge1`$ and $`d\in\mathbb Z/m\mathbb Z`$, an $`n\times n`$ matrix
over $`\mathbb Z/m\mathbb Z`$ is semimagic with common sum $`d`$ if every row and column sums to
$`d`$. Its length is the least $`L`$ with $`A=\sum_{t=1}^L c_tP_{\pi_t}`$, $`c_t\in\mathbb Z/m\mathbb Z`$,
$`P_\pi`$ permutation matrices; $`B_m(n,d)`$ is the largest length over such matrices.

**Theorem (what this entry establishes).** For all $`m\ge2`$, $`n\ge1`$ and every $`d`$:

1. (this file, Steps 1–2) $`B_m(n,d)\le(m-1)(\lceil2n/m\rceil+9)+8(m-1)(m-2)`$;
2. ([`supporting/54.01-linear-balance.md`](supporting/54.01-linear-balance.md), using the rounding
   of Step 1 and the signed transport lemma of
   [`supporting/54.01-binary-balance.md`](supporting/54.01-binary-balance.md))
   $`B_m(n,d)\le(m-1)\lfloor2n/m\rfloor+1+4300m`$;
3. (lower bound, Öztürk's construction completed to an arbitrary common sum) for $`n\ge m`$,
   $`B_m(n,d)\ge\lceil(2-2/m)(n-1)\rceil`$.

Hence $`B_m(n,d)=(2-2/m)n+O(m)`$ uniformly in $`n,m,d`$. The exact finite maximum (Myerson's
sharp-bound question) is **not** determined. The ranked contribution is item 2; item 1 is the
same order of error as Öztürk's §5 (see below), and the intermediate $`O(m\log m)`$ bound of the
binary file is superseded by item 2.

## Prior work and what is new (verification campaign)

- Leading coefficient $`2-2/m`$, the designated-cell lower bound and a cubic additive error:
  M. Öztürk, *Permutation length of semimagic matrices modulo m*, preprint dated 6 December
  2026, Theorem 1 (GitHub repository `MstfOztrk/semimagic-permutation-length`, file
  `paper/semimagic-permutation-length-en.md`, first committed 6 December 2026, 14:50 UTC).
- The quadratic additive error of item 1, by the same protected (iterated-rounding) choice of
  pairs $`(b,a_e-b)`$ as Step 1 here, is in the same preprint, §5 "Sparse rounding variant"
  (bound $`2(m-1)n/m+8(m-1)+16(m-1)^2`$). Step 2's direct block completion differs from
  Öztürk's correction by a modular lift, but gives the same order.
- The baseline $`(m-1)n`$ is Leep–Myerson, *Marriage, Magic, and Solitaire*, Amer. Math.
  Monthly 106 (1999) 419–429, §9.
- **What this entry adds:** the $`O(m)`$ additive error of item 2 (two-level anchor/digit
  aggregation in the rounding and signed two-level transport). No other work containing an
  additive error below $`O(m^2)`$ was found (searches in the review report).

## Reproducibility (verification campaign)

The proof does not depend on computation (role: SANITY-ONLY). From this directory:
`python3 checks/semimagic_round_transport.py` (~2 s, "48 instances verified by rational
arithmetic"), `python3 checks/semimagic_binary_balance.py` (~10 s, "1322 signed residue-zero
vectors and 60 entire matrices passed exactly"), `python3 checks/semimagic_linear_balance.py`
(~55 s, last line "66 entire matrices passed exactly, including transport and Hall
reconstruction"). Dependencies: Python 3 with `sympy`. The scripts run the constructions on
random matrices with $`n\le3`$ and assert the intermediate bounds and exact reconstruction; at
these sizes the displayed upper bounds are far above the trivial $`(m-1)n`$, so they test the
construction, not the size of the bound.

---

## Historical quadratic-error proof and alternative completion

**Audit correction:** The current version of Öztürk §5 already states the per-color protected rounding and quadratic additive order. This earlier draft is retained for its alternative completion and as a historical pass, not as evidence of priority. See 54.01-linear-balance.md for the surviving linear-error claim.

**Source and prior boundary.** [Myerson's question about sharp bounds for
general moduli](https://mathoverflow.net/questions/518449/permutation-decompositions-of-semimagic-matrices-modulo-3-a-stronger-upper-boun)
follows his mod-three question. [Öztürk's Dec. 6 preprint, Theorem 1](https://github.com/MstfOztrk/semimagic-permutation-length/blob/main/paper/semimagic-permutation-length-en.md)
already obtains the correct leading coefficient $`2-2/m`$ and an
explicit $`O(m^3)`$ additive upper error. We do **not** count the
leading coefficient as new. We give an $`O(m^2)`$ additive upper
error, uniformly in $`n,m`$, by a different rounding and exact
completion, with a matching leading term for each fixed common
residue. This is a substantial partial to sharp finite bounds;
the exact maximum is not determined.

Let $`B_m(n,d)`$ be the largest minimum length among $`n\times n`$
matrices over $`\mathbb Z/m\mathbb Z`$ with common line sum $`d`$.
For $`m\ge2,n\ge1`$ our bound is

```math
B_m(n,d)\le
(m-1)(\lceil2n/m\rceil+9) + 8(m-1)(m-2).
```

For $`n\ge m`$ the prior single-hit counting lower bound, applied
with the same upper-left block but completed to any given common
line sum $`d`$, gives

```math
B_m(n,d)\ge \lceil(2-2/m)(n-1)\rceil .
```

## Step 1: simultaneous two-hit rounding with error at most eight

For each cell $`e=(i,j)`$ of residue $`a_e`$ and each $`b\in \mathbb Z/m\mathbb Z`$, there is an option giving the ordered pair
of residues $`(b,a_e-b)`$. Initially assign weight $`1/m`$ to each
option of each cell. Ignore residue zero in counting loads. Each
line (row or column) and each nonzero residue has fractional load
$`2n/m`$. The sum of the coefficients of any option across all
load constraints is at most 4: each of the two nonzero hits counts
once in a row and once in a column, with multiplicity if they agree.

We round the option weights to 0 or 1, preserving exactly one choice
in each cell and all but bounded error at every load. Call an option
weight active if strictly between 0 and 1, and let $`F`$ count the
active weights. A cell containing an active option contains at least
two of them because its total weight is one. Thus at most $`F/2`$
active-cell equations must be preserved. Protect a load equation
only while the sum of its coefficients over active weights exceeds
8. There are at most $`4F/9`$ such equations because the coefficients
are integers and the total incidence weight is at most $`4F`$.
Hence if $`F>0`$, there are strictly fewer than $`F`$ protected
equations in the active variables. Pick a nonzero null direction
of these homogeneous equations. Move along it until some active
weight first reaches an endpoint of $`[0,1]`$, keeping all other
weights in that interval. Freeze every endpoint reached. This
strictly decreases $`F`$, and all cell equations remain true.

When any load is first unprotected, its value has not yet changed
from $`2n/m`$ (or it was unprotected at the start), and its remaining
active coefficient sum is at most eight. It can never become
protected again because the active set only shrinks. Its final
value therefore differs from $`2n/m`$ by at most eight. The final
integer pair choices have exactly the desired per-cell residues.

## Step 2: complete all color loads without changing any cell residue

Let $`P=\lceil 2n/m\rceil+8`$. For each color $`r=2,\ldots,m-1`$
prescribe the final load $`P_r=P`$ in every row and column.
For color 1 prescribe

```math
P_1=P+8(m-1)(m-2)+c,\qquad 0\le c<m,
```

choosing the unique $`c`$ for which $`\sum_r rP_r\equiv d\pmod m`$.
For any line, let $`h_r`$ be its deficit relative to the prescribed
load. Each $`h_r\ge0`$, and for $`r\ge2`$ it is at most 16: the
rounding bound gives $`h_r<17`$, and it is an integer. Also
$`h_1\ge 8(m-1)(m-2)=16\sum_{r=2}^{m-1}(m-r)`$, hence

```math
z=\frac{h_1-\sum_{r=2}^{m-1}(m-r)h_r}{m}
```

is nonnegative. It is an integer because the deficits' weighted
residue sum is zero: both the original line load and the prescribed
one have residue $`d`$.

Each line's deficit vector is therefore the sum of $`h_r`$ copies
of the block consisting of one hit of color $`r`$ and $`m-r`$
hits of color 1, for each $`r\ge2`$, and $`z`$ copies of the block
of $`m`$ color-1 hits. Every block is zero modulo $`m`$. The totals
of the row and column deficits for a given color coincide, because
each original hit contributes once to a row and once to a column.
The totals of the quotas for each block also coincide, by the
linear formulas for $`h_r,z`$. For each type of block independently,
use an ordinary integer transport matrix to place its row/column
quotas into cells. This fills the deficits and adds zero residue
in each cell. The matrix of color-$`r`$ multiplicities is now a
nonnegative integer matrix with all line sums $`P_r`$. Hall's
theorem decomposes it into $`P_r`$ permutation matrices by repeatedly
removing a perfect matching of its support. Weight them by $`r`$
and sum over colors. Finally
$`\sum_rP_r\le(m-1)(\lceil2n/m\rceil+9)+8(m-1)(m-2)`$.

## Lower bound and joint regimes

For each $`r=1,\ldots,m-1`$ make one of the first $`n-1`$ rows
constant $`r`$ on the first $`n-1`$ columns, and complete the last
row and column to common sum $`d`$. There is no consistency
obstruction: the two equations for the last entry agree by summing
the other entries. This is Öztürk's designated-cell witness method.
If a decomposition has $`L`$ terms and $`L_r`$ coefficients equal
to $`r`$, a designated cell hit only once must use coefficient $`r`$,
and all other designated cells need two or more hits. Thus
$`L+L_r\ge2(n-1)`$. Summing over $`r\ne0`$ gives the claimed lower
bound in every residue class. The upper error is now quadratic in
$`m`$; in particular the additive error is $`o(n)`$ whenever
$`m=o(\sqrt n)`$, rather than only when $`m=o(n^{1/3})`$ under the
earlier displayed cubic bound. No claim is made that the quadratic
additive dependence is necessary.
