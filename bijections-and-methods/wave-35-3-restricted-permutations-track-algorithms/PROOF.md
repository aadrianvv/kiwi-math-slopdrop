> **ID:** `Wave 35.3` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [Spahn–Zeilberger (2022), restricted permutations (arXiv:2211.02550)](https://arxiv.org/abs/2211.02550)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/restricted_permutations_tracks.py`](checks/restricted_permutations_tracks.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Source corrected to Spahn–Zeilberger arXiv:2211.02550 (fixing earlier dark-matter ID). Aug 2026 holonomicity and residue relabeling unclaimed; retained scope is the O(n^6) arithmetic-operation bound for signed and unsigned (3,3) DP.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Exact track algorithms for restricted permutations

**Scope.** This answers the explicit algorithm-design-and-implementation request
at the end of §9 in [Spahn–Zeilberger (2023)](https://arxiv.org/abs/2211.02550):
compute both $`a_{3,3}(n)`$ and $`b_{3,3}(n)`$ in $`O(n^6)`$ arithmetic operations.
It is an algorithm answer, not a claim to have newly established holonomicity.

**Theorem.** For fixed positive $`(r,s)`$, let $`a_{r,s}(n)`$ count permutations
with no $`\pi_{i+r}-\pi_i=s`$, and let $`b_{r,s}(n)`$ forbid both differences
$`\pm s`$. Each count can be computed exactly with $`O(n^{2r})`$ arithmetic
operations and $`O(n^{2r-1})`$ integer cells. In particular both requested
algorithms have the stated sixth-degree bound. The accompanying Python
implementation uses exact integers. The bounds count arithmetic operations
and cells, not bit operations. The stored integers have at most $`O(n\log n)`$
bits for fixed parameters.

**Inclusion–exclusion.** Split position slots into $`r`$ ordered tracks by
residue modulo $`r`$; let $`h_j`$ be their lengths. Similarly list the values
in their $`s`$ increasing residue chains. A bad bond is an edge $`x,x+s`$ of
a value chain, whose endpoints occur consecutively in a position track
in increasing order (signed) or either order (absolute). For a selected
subset of bad bonds, the connected components are consecutive blocks in
the value chains. They have to occur as contiguous units in position tracks.
Indeed the image of a path of $`\ell-1`$ specified adjacencies in a position
track is a consecutive interval; its order is forced for the signed count
and has two orientations for the absolute count if $`\ell\ge2`$.
A block of length $`\ell`$ contributes $`(-1)^{\ell-1}\nu_\ell`$, where
$`\nu_\ell=1`$ in the signed case and in the absolute case equals 1 for a
singleton and 2 otherwise. Once blocks have been assigned to tracks with
the correct loads, a track with $`z_j`$ distinctly labeled blocks contributes
$`z_j!`$ block orders. No condition is imposed on the unselected bonds,
as required by inclusion–exclusion.

**Constant amount of arithmetic per state (fixed $`r`$).** Process the
value chains in fixed order, using states $`(W,Z)`$ where $`w_j`$ is the
number of positions consumed on track $`j`$ and $`z_j`$ its block count.
The total $`|W|`$ determines the consumed prefix of the concatenated value
chains. Let $`D(W,Z)`$ be the sum of weights for prefix subdivisions and
track assignments, before the factorial orders. The empty state has
weight 1, all invalid states zero. For $`|W|>0`$, let $`L`$ be the number of
elements of the current chain in the consumed prefix; at a chain's last
element it is the full chain length. Define

```math
F_j(W,Z)=\sum_{t=1}^L (-1)^{t-1}D(W-te_j,Z-e_j).
```

Here $`t`$ is the last block length and $`j`$ its assigned track. Consequently
in the signed case $`D=\sum_jF_j`$; in the absolute case
$`D=\sum_j(2F_j-D(W-e_j,Z-e_j))`$, since a singleton has only one orientation.
For both computations the auxiliary sum obeys

```math
F_j(W,Z)=D(W-e_j,Z-e_j)-\mathbf1_{L>1}F_j(W-e_j,Z).
```

This follows by removing the first term and shifting $`t`$ by one. Crucially,
when $`L>1`$ the shorter prefix ends in the same chain, so its alternating
sum has exactly the right stopping point. This yields a linear sweep over
total load. The answer is

```math
\sum_Z D((h_1,\ldots,h_r),Z)\prod_j z_j!.
```

There are $`O(n^{2r})`$ states with $`0\le z_j\le w_j\le h_j`$; each transition
uses $`O(r)`$ arithmetic operations. At a fixed total load the first $`r-1`$
coordinates determine the final load coordinate. Only two load layers are
needed, with $`O(n^{2r-1})`$ cells in total. Each pre-factorial state coefficient
is bounded in magnitude by the number of subdivisions, assignments and
orientations, at most $`(4r)^n`$; the final factorial weights give at most
$`O(n\log n)`$-bit integers even before cancellation. Empty chains may be
dropped and the case $`n\le\max(r,s)`$ simply gives $`n!`$.

**Prior-work boundary.** The 2023 paper already uses inclusion–exclusion
and tilings, and its postscript discusses Matsuo's $`O(n^4)`$ treatment of
the $`(2,2)`$ signed case and the subsequent unsigned computation. It
explicitly solicits the implemented $`O(n^6)`$ algorithms at $`(3,3)`$.
[Jaideep Sai Padhi's 2026 proof](https://github.com/jaideepsaipadhi/restricted-permutations-holonomicity),
[acknowledged on Zeilberger's page](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/perms.html),
already solves the separate holonomicity question and uses the same residue
relabeling idea. The contribution asserted here is only the exact algorithm
with the constant-per-state alternating suffix recurrence and complexity
bound. The public tabs [A189282](https://oeis.org/A189282) and
[A117574](https://oeis.org/A117574) already contain much longer
numerical runs; Padhi contributed later signed terms, and Kotesovec
provided Mathematica code. The novelty claim is not the term values or
the first program to produce them, but the stated recurrence and its
arithmetic complexity. No matching complexity proof with implementation
for both variants was located in the checked sources. Reinspect the
2026 Padhi term-generation method if its source becomes public; this
is not a priority certification.

**Replay.** Run `python checks/restricted_permutations_tracks.py --check`.
The replay matches both published OEIS tables at $`n=10,15,20`$.
The runtime theorem does not depend on these numerical checks.
