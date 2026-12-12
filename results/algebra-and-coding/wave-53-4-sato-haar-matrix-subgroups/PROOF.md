> **ID:** `Wave 53.4` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [MathOverflow 509149](https://mathoverflow.net/q/509149)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-53-4.md)

---

# 53.04 | Exact probability for a $`p`$-adic random image with two subgroup constraints

**Original source.** [Kosuke Sato, MathOverflow 509149 (2026)](https://mathoverflow.net/questions/509149/abelian-p-groups-counting).
We give the probability for all valid inputs and disprove dependence
only on the subgroup type and cotype in the quotient. We also address
the proposed left action on the matrices, as written in the question.

Let $`\Lambda=\mathbb Z_p^n`$, $`K\subseteq G\subseteq\Lambda`$,
$`Q=\Lambda/K`$ and $`H=G/K`$. The subgroups can be replaced by their
closures if necessary: a finite-index $`\mathbb Z_p`$-sublattice
$`L`$ is closed, and $`L+G=\Lambda`$ is a condition in the finite
discrete quotient $`\Lambda/L`$. Use the decomposition

```math
Q\simeq\bigoplus_{j=1}^s Q_{b_j},\qquad
Q_b=\mathbb Z/p^b\mathbb Z,\quad Q_\infty=\mathbb Z_p
```

with each $`b_j\ge1`$ or $`\infty`$. Let $`A`$ be the proposed cokernel
type, and write its positive exponents as $`a_1\ge\cdots\ge a_\ell`$.
A trivial target corresponds to $`\ell=0`$. Set

```math
V=Q/pQ,\quad W=(H+pQ)/pQ,\quad
F_{<a}=(Q[p^{a-1}]+pQ)/pQ,\quad
d_i=\dim_{\mathbb F_p}W-\dim_{\mathbb F_p}(W\cap F_{<a_i}).
```

Here $`Q[p^{a-1}]`$ denotes the elements annihilated by $`p^{a-1}`$, so
$`F_{<a}`$ is the span of exactly those summands with $`b_j<a`$.

The probability is zero if any $`d_i<i`$; otherwise it is

```math
\boxed{\Pr=
\frac{|A|^{-n}}{|\mathrm{Aut} A|}
\left(\prod_{k=1}^n(1-p^{-k})\right)
p^{\sum_{i,j}\min(a_i,b_j)}
\prod_{i=1}^{\ell}(1-p^{\,i-1-d_i}).}
```

As usual $`\min(a_i,\infty)=a_i`$, and empty products are one.

## Proof of the probability formula

First fix a finite-index lattice $`L\subseteq\Lambda`$ with quotient
isomorphic to $`A`$. The independent Haar columns of $`M`$ all lie in
$`L`$ with probability $`|A|^{-n}`$. In a fixed basis of $`L`$ they
then form a Haar matrix; they generate $`L`$ precisely if it is
invertible modulo $`p`$, of probability $`\prod_{k=1}^n(1-p^{-k})`$.
This does not depend on the embedding of $`L`$. The condition
$`K\subseteq L`$ allows us to count such $`L`$ as kernels of continuous
surjections $`\phi:Q\to A`$; each kernel is counted $`|\mathrm{Aut}A|`$
times. The condition $`L+G=\Lambda`$ is exactly $`\phi(H)=A`$, which
itself implies surjectivity of $`\phi`$.

There are $`p^{\sum_{i,j}\min(a_i,b_j)}`$ homomorphisms $`Q\to A`$;
sample uniformly from them. In target summand $`i`$, a source summand
$`Q_{b_j}`$ can contribute any residue modulo $`p`$ if $`b_j\ge a_i`$,
and only zero if $`b_j<a_i`$. All allowed entries are independent
uniform residues. Thus modulo $`p`$, row $`i`$ is uniform in
$`F_{<a_i}^{\perp}\subseteq V^*`$. Restricted to $`W`$ this gives a uniform
linear functional in the space $`(W\cap F_{<a_i})^\perp\subseteq W^*`$:
any linear functional on $`W`$ vanishing on its intersection with
$`F_{<a_i}`$ extends to $`V`$ with the required vanishing. These row
spaces have dimensions $`d_i`$ and are nested increasingly by the
order of the target exponents. Conditional on the first $`i-1`$ rows
being independent, their span lies in the $`i`$-th row space, so the
next row avoids it with probability $`1-p^{i-1-d_i}`$. If $`d_i<i`$
for some $`i`$, no independent set of such rows exists. Finally
$`\phi(H)=A`$ iff its reduction surjects onto $`A/pA`$: if
$`\phi(H)+pA=A`$, iteration gives $`\phi(H)+p^kA=A`$ and then
$`\phi(H)=A`$. This establishes the rank test and the product.

## Type and cotype are not enough, for any prime

Take the same ambient quotient $`Q=C_p\oplus C_{p^2}\oplus C_{p^3}`$
in rank $`n=3`$, with generators $`x,y,z`$ in the indicated order, and
use target $`A=C_{p^2}`$. In this single $`Q`$ define

```math
H_1=\langle x+y+pz,\ p^2z\rangle,\qquad
H_2=\langle x+pz,\ py\rangle.
```

Both $`H_i`$ are of type $`C_{p^2}\oplus C_p`$:
their first generators have order $`p^2`$, their second ones order
$`p`$, and the unique order-$`p`$ subgroup of the first generator's
cyclic group is different from the second generator's subgroup.
Both quotients $`Q/H_i`$ are also of type $`C_{p^2}\oplus C_p`$.
For $`H_1`$, eliminating $`x=-y-pz`$ and using $`p^2z=0`$ reduces the
remaining relations to $`py=0,\ p^2z=0`$; for $`H_2`$, eliminating
$`x=-pz`$ gives the same relations. Nevertheless the mod-$`p`$ image
of $`H_1`$ is the line spanned by $`\bar x+\bar y`$, whereas that of
$`H_2`$ is the line spanned by $`\bar x`$. Since $`F_{<2}=\langle\bar x\rangle`$,
the ranks for the target are respectively 1 and 0. For the preimages
$`G_i`$ of these $`H_i`$ in $`\Lambda`$ the resulting probabilities
are $`p^{-3}\prod_{k=1}^3(1-p^{-k})`$ and zero. Here
$`|\mathrm{Hom}(Q,A)|=p^5`$ and $`|\mathrm{Aut}A|=p^2-p`$.

The proposed action by **left** multiplication on the set of matrices
need not be transitive either. With $`G=\Lambda=\mathbb Z_p^2`$, $`K=0`$
and target $`C_p`$, both $`\mathrm{diag}(p,1)`$ and
$`\mathrm{diag}(1,p)`$ are admissible. Their kernels modulo $`p`$
are different, and left multiplication by an invertible matrix preserves
that kernel. This observation refers to the set of matrices in the question,
not to possible actions on an image-lattice quotient of that set.

**Scope and checks.** The factor for each fixed lattice is the standard
Haar-random generation argument. The new candidate is its exact refinement
by the nested ranks of the embedded subgroup and the obstruction to using
only type and cotype, not the underlying Cohen–Lenstra law.

The finite replay enumerates every homomorphism in the two examples at
$`p=2,3,5`$, and in small mixed-exponent and repeated-exponent tests.
(*Verification campaign:* that replay was not bundled with the entry. A replay written in
review is [`checks/check_flag_rank_formula.py`](checks/check_flag_rank_formula.py); see the
Reproducibility section at the end.)
With $`G=\Lambda`$ and $`K=0`$, the subgroup condition is vacuous and
the main formula specializes to the usual finite-rank Haar law.

## Dual finite-group companion (not a separate wave row)

[Yifeng Huang, MO 499801 (2025)](https://mathoverflow.net/questions/499801/counting-subgroups-independent-from-a-fixed-subgroup-of-an-abelian-p-group)
also asks for the number of order-$`p^h`$ subgroups disjoint from a fixed
subgroup, and whether it is determined by the three types. For a finite
abelian $`p`$-group $`D`$ with subgroup $`E`$, use $`Q=D^\vee`$, the
character dual, and $`H=E^\perp`$. Taking annihilators gives a bijection
from candidates $`N`$ to $`L=N^\perp`$ of index $`p^h`$, with
$`N\cap E=0`$ iff $`L+H=Q`$. Sum the homomorphism count above divided by
$`|\mathrm{Aut}A|`$ over all target types of order $`p^h`$, with
no Haar weight. The [existing Möbius approach](https://mathoverflow.net/questions/499801/counting-subgroups-independent-from-a-fixed-subgroup-of-an-abelian-p-group)
counts via the ambient subgroup lattice instead; the nested ranks avoid
enumerating that lattice.

For the counterexample take $`D=Q^\vee`$, $`E_i=H_i^\perp`$ in the same
two examples above, and $`h=2`$. The three types agree in the two
examples. The elementary abelian target of order $`p^2`$ cannot occur
in either example, since $`W`$ has dimension 1. The cyclic target gives
respectively $`p^3`$ and 0 kernels. Thus the counts of disjoint subgroups
are different even though $`D,E,D/E`$ have identical types. This is the
same flag-rank proof and counterexample, not an additional solve in the
wave tally.

## Prior work and what is new (verification campaign)

- The factor $`|A|^{-n}\prod_{k=1}^n(1-p^{-k})`$ for the event $`\mathrm{im}(M)=L`$ of a fixed
  lattice $`L`$ with $`\Lambda/L\simeq A`$, and its specialization (for $`K=0`$, $`G=\Lambda`$) to
  $`\frac{1}{|\mathrm{Aut}A|}\prod_{k=1}^{n}(1-p^{-k})\prod_{k=n-\ell+1}^{n}(1-p^{-k})`$, are the
  standard finite-$`n`$ Cohen–Lenstra computation (Friedman–Washington; see e.g. Cheong–Huang,
  arXiv:1812.11728). Counting lattices as kernels of surjections and the Nakayama reduction
  $`\phi(H)=A\iff\phi(H)+pA=A`$ are standard.
- For the dual counting problem, R. Woodroofe's answer to MO 499801 (30 Sep 2025) gives a
  Möbius-inversion formula over the subgroups between $`H+pG`$ and $`G`$. Its closing remark
  ("Unless I'm mistaken, $`g(G)`$ depends only on $`G`$ and $`G/H`$") is contradicted by the
  counterexample above: $`Q`$ and $`Q/H_i`$ have the same types for $`i=1,2`$, but the numbers of
  index-$`p^2`$ subgroups $`L`$ with $`L+H_i=Q`$ are $`p^3`$ and $`0`$.
- **What this entry adds:** the closed formula for Sato's probability through the flag ranks
  $`d_i`$, and the example showing that the type of $`H`$ and of $`Q/H`$ (and, dually, of
  $`D,E,D/E`$) do not determine the answer. No earlier source with either was found (searches
  in the review report). The remark on left multiplication answers the transitivity question
  only for the action on matrices as written; whether the stabilizer acts transitively on the
  admissible image lattices is not addressed.

## Reproducibility (verification campaign)

The proof does not use computation (role: SANITY-ONLY). `python3 checks/check_flag_rank_formula.py`
(pure Python 3, exact arithmetic, about 12 s) compares the boxed formula with an exact
enumeration of all $`2\times2`$ matrices mod $`p^e`$ in 19 cases ($`p=2,3`$; with and without
$`\mathbb Z_p`$ summands in $`Q`$; cyclic and non-cyclic targets), and checks the counterexample
for $`p=2,3,5`$ by enumerating $`\mathrm{Hom}(Q,A)`$ directly. Expected last line: `all checks passed`.
