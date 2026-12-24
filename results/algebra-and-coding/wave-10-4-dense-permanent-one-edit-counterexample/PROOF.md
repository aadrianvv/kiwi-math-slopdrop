> **ID:** `Wave 10.4` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2016
> **Target / Source:** [Thomassé, Barbados 2016 Open Problems, Question 25](https://web.math.princeton.edu/~pds/barbados2016/openproblems.html)
> **Verification Status:** ✅ `KiwiLean.Wave10_4.wave10_4_ranked_closure` proves the full balanced binary counterexample with exact degree `3m−3`, nonzero determinant and zero permanent modulo 3 after every single-entry residue edit, plus arbitrarily large strict-density examples. The strict two-module cold replay passed with 4 allowed-axiom reports. [Lean scope and replay](../../../formalization/WAVE10-4-SCOPE.md).
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared] Full counterexample to Thomassé’s exact Barbados 2016 Q25: balanced bipartition with min degree n-3, biadjacency matrix invertible mod 3, and no single-entry edit making permanent nonzero mod 3.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-10-4.md)

---

# A nearly complete invertible bipartite graph whose permanent resists one edit

Candidate Wave 10. [Thomassé, Barbados 2016, Question 25](https://web.math.princeton.edu/~pds/barbados2016/openproblems.html)
asks whether in a dense balanced bipartite graph whose 0/1 matrix
has nonzero determinant mod 3, some change of a single entry
can make its permanent nonzero mod 3. This is separate from the
2017 random graph question. The answer is **no**, even at
minimum degree $`n-3`$ and for infinitely many orders.
Targeted searches found the workshop statement, not this
counterexample; no independent priority certification.

Take an integer $`m\ge6`$ divisible by 3, put $`n=3m`$, and set

```math
B=\mathrm{diag}(B_0,\dots,B_0),\qquad
B_0=\begin{pmatrix}0&1&1\\1&0&1\\1&1&1\end{pmatrix},
\qquad M=J_n-B.
```

Then $`\det B_0=1`$ and $`\mathrm{per}B_0=3`$.
Every row and column of $`M`$ has at most three zeros.
By the rank-one determinant lemma,
$`\det M=(-1)^n\det B\,(1-\mathbf1^\top B^{-1}\mathbf1)`$.
The scalar in the parentheses is $`1`$ in $`\mathbb F_3`$,
since the correction is $`m`$ identical block summands.
In particular $`M`$ is invertible mod 3.

For any square $`s\times s`$ 0/1 matrix $`H`$, write $`r_j(H)`$
for its $`j`$-rook count (the number of $`j`$ ones in distinct
rows and columns). Expanding the factors in the permanent gives

```math
\mathrm{per}(J_s-H)
=\sum_{j=0}^s(-1)^j r_j(H)(s-j)! .
```

Mod 3 only deficits $`s-j=0,1,2`$ matter.
This applies to $`H=B`$ or any matrix obtained by deleting
equal numbers of rows and columns from $`B`$: the remnant
can have rectangular damaged blocks, but the rook polynomials
still multiply across those blocks. If at least three untouched
$`B_0`$ blocks remain, every product term with deficit at most
two uses a full three-rook placement in some untouched block.
That factor is $`r_3(B_0)=3`$. Consequently the permanent
vanishes mod 3 on $`M`$ and on every minor formed by deleting
one row and one column (at most two blocks were damaged).

Changing a single entry changes the permanent by the entry
increment times its permanent cofactor. All those cofactors,
and the starting permanent, are zero mod 3, so no change
can have the requested effect. Given any fixed
$`0<\varepsilon<1/2`$, the minimum degree $`n-3`$ is larger
than $`(1/2+\varepsilon)n`$ for large $`m`$. This refutes
the statement even in the asymptotic dense regime.

The same construction withstands any $`t`$ changes with
$`m-2t\ge3`$, even changes not restricted to 0/1:
expand the permanent in the increments. A monomial in
$`j\le t`$ changed entries in distinct rows and columns is
multiplied by the corresponding permanent minor of $`M`$.
The remaining $`B`$ matrix has at least $`m-2j\ge3`$
undamaged blocks, so every term still vanishes mod 3.

## Prior work and what is new

The question is Thomassé's in the Barbados 2016 open-problem list (25th problem
of the page): for balanced bipartite G with δ(G) > (1/2+ε)n and biadjacency matrix
M with det M ≢ 0 (mod 3), can one entry of M be changed so that per M ≢ 0
(mod 3)? The page records no update for it. The tools used here are classical:
the matrix determinant lemma and the rook-polynomial expansion
per(J_s − H) = Σ_j (−1)^j r_j(H)(s−j)! (Riordan, *An Introduction to
Combinatorial Analysis*, 1958; Kaplansky–Riordan). Targeted searches (arXiv
abstracts, web) found no earlier counterexample or discussion of this question.

**What is new here:** the explicit family M = J_{3m} − diag(B₀,…,B₀) (3 | m, m ≥ 6)
answering the question negatively at minimum degree n−3, and its extension to
t simultaneous edits when m − 2t ≥ 3.

## Reproducibility

The single-edit theorem is checked in Lean
(`formalization/KiwiLean/Wave10_4.lean`, `dense_counterexample` and
`arbitrarily_dense_counterexamples`); the t-edit extension in the last paragraph is
not formalized. The bundled script is **SANITY-ONLY**:

```
python3 checks/replay_dense_permanent.py   # standard library, < 1 s
```

For n = 18 it checks full rank over F₃, per M ≡ 0, and per ≡ 0 for the 18
cofactor representatives (row in block 0, column in block 0 or 1; the others follow
by simultaneous block permutation). Expected output:
`n=18: full rank, zero permanent, all cofactors zero via 18 block-orbit representatives`.
