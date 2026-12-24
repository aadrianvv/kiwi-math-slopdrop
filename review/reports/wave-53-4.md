---
id: Wave 53.4
rank: 211
path: results/algebra-and-coding/wave-53-4-sato-haar-matrix-subgroups/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — per-lattice factor is the standard Friedman–Washington computation; the counterexample also refutes the closing remark of Woodroofe's answer to MO 499801 (Sep 2025)
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The flag-rank formula for Pr[im M + G = Z_p^n, cok M ≅ A, im M ⊇ K] is correct (checked against exact enumeration in 19 cases) and the type/cotype counterexample holds for p = 2, 3, 5; the claimed replay was not bundled, so one was added.
---

## 1. Statement reviewed

$`\Lambda=\mathbb Z_p^n`$, closed $`K\subseteq G\subseteq\Lambda`$, $`Q=\Lambda/K\simeq\bigoplus_j Q_{b_j}`$
($`b_j\in\{1,2,\dots,\infty\}`$), $`H=G/K`$, target $`A`$ of type $`a_1\ge\dots\ge a_\ell`$,
$`W`$ = image of $`H`$ in $`Q/pQ`$, $`F_{<a}`$ = span of the summands with $`b_j<a`$,
$`d_i=\dim W-\dim(W\cap F_{<a_i})`$. Claim: for Haar $`M\in M_n(\mathbb Z_p)`$,
$`\Pr[\mathrm{im}M+G=\Lambda,\ \mathrm{cok}M\simeq A,\ K\subseteq\mathrm{im}M]`$ is $`0`$ if some
$`d_i<i`$, otherwise $`|A|^{-n}|\mathrm{Aut}A|^{-1}\prod_{k\le n}(1-p^{-k})\,p^{\sum\min(a_i,b_j)}\prod_i(1-p^{i-1-d_i})`$.
Plus: an example ($`Q=C_p\oplus C_{p^2}\oplus C_{p^3}`$, $`H_1,H_2`$ both of type and cotype
$`(2,1)`$, $`A=C_{p^2}`$) with probabilities $`p^{-3}\prod_{k\le3}(1-p^{-k})`$ and $`0`$; left
multiplication on the matrix set is not transitive; a dual corollary for MO 499801.

Source: MO 509149 (K. Sato, 15 Mar 2026; no answers; comments by YCor and GH only) asks exactly
this probability, hopes it depends only on the type and cotype of $`G`$ in $`\Lambda/K`$ (corrected in
a comment), and suggests that the stabilizer $`A_{G,K}`$ acts transitively on the matrix set $`X`$.
The entry answers the first question completely and the hope negatively. The transitivity
remark is correct for the action on $`X`$ by left multiplication as written (trivially, since
$`X`$ is right-$`\mathrm{GL}_n`$-invariant and left multiplication fixes $`\ker\bar M`$); the more
natural action on admissible image lattices is not addressed — I added a sentence saying so.

## 2. Correctness

Read in full. Per-lattice factor ✓ (standard). Kernel count via surjections $`Q\to A`$ up to
$`\mathrm{Aut}A`$ ✓; $`L+G=\Lambda\iff\phi(H)=A`$ ✓; Nakayama ✓. $`|\mathrm{Hom}(Q_b,C_{p^a})|=p^{\min(a,b)}`$
and the mod-$`p`$ row of target $`i`$ is uniform on $`F_{<a_i}^\perp`$ (entries from summands with
$`b_j<a_i`$ lie in $`p^{a_i-b_j}C_{p^{a_i}}`$) ✓; restriction to $`W`$ is a surjection onto
$`(W\cap F_{<a_i})^\perp`$ ✓; nested because $`a_i`$ decreases ✓; sequential independence product ✓.
Specialization $`K=0,G=\Lambda`$ gives Friedman–Washington's finite-$`n`$ law ✓ (checked
algebraically).
Independent checks (scratch, then bundled): exact enumeration of all $`2\times2`$ matrices mod
$`p^e`$ ($`p=2,e=3`$; $`p=3,e=2`$) in 19 configurations, including $`Q`$ with $`\mathbb Z_p`$ summands,
zero cases and the non-cyclic target $`(2,1)`$: formula = enumeration in all. Counterexample:
direct enumeration of $`\mathrm{Hom}(Q,A)`$ for $`p=2,3,5`$: $`H_i`$, $`Q/H_i`$ both of type $`(2,1)`$;
#kernels with $`L+H_i=Q`$ = $`p^3`$ vs $`0`$ for $`A=C_{p^2}`$, $`0`$ for $`A=C_p^2`$; probabilities
$`21/512`$ vs $`0`$ at $`p=2`$ ✓. Dual bijection $`N\mapsto N^\perp`$, $`(N\cap E)^\perp=N^\perp+E^\perp`$ ✓.

## 3. Edge cases and hypotheses

$`\ell=0`$ (trivial target: probability that $`M`$ is invertible and the conditions are vacuous) ✓;
$`\ell>\dim W`$ gives 0 ✓; non-closed subgroups replaced by closures ✓; $`b_j=\infty`$ ✓ (tested).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 509149 (Sato, 2026) | source | API: body, revisions, comments read |
| MO 499801 (Huang, 2025) and Woodroofe's answer | dual companion; Möbius approach | API: question and answer read |
| Friedman–Washington finite-n law (via Cheong–Huang arXiv:1812.11728) | per-lattice factor (added credit) | abstract; standard |

## 5. Prior work

arXiv: `abs:"Haar" AND abs:"cokernel" AND abs:"image" AND abs:subgroup` (0), `abs:"cokernel" AND
abs:"random matrix" AND abs:flag AND abs:"p-adic"` (0), `abs:"Cohen-Lenstra" AND abs:"subgroup" AND
abs:"image"` (1, unrelated), `au:Huang_Yifeng` (19; flag Cohen–Lenstra papers 2403.09909,
2508.10127 concern cokernels of products, not this event), `abs:"cotype" AND abs:"abelian
p-group" AND abs:subgroup` (0), Sato author search (unrelated). Zenodo: `509149`, `499801`,
`"type and cotype"`, `cokernel AND Haar`, `"Cohen-Lenstra"` (15, none relevant), several AND
phrase queries (0). MO: both threads read in full. One web search.
Finding: no work with the formula or the counterexample. Relevant earlier material: the standard
per-lattice factor; Woodroofe's Möbius formula for the dual count (whose closing remark that the
count depends only on $`G`$ and $`G/H`$ the entry's example contradicts — now noted in the proof).
Classification NO-EARLIER-MATCH; the argument is short and elementary.

## 6. Reproducibility

Entry claimed a replay ("enumerates every homomorphism … at p = 2, 3, 5") but bundled none.
Added `checks/check_flag_rank_formula.py`: `python3 checks/check_flag_rank_formula.py` → exit 0,
~12 s, last line `all checks passed`. SANITY-ONLY.

## 7. Changes made

- 7e1940f [Wave 53.4] Add sanity replay, credits and transitivity scope note

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope/credit: "MO 509149: exact Haar probability via flag ranks of the image of G/K mod p; counterexample to dependence on type and cotype (also contradicts the closing remark of Woodroofe's MO 499801 answer); per-lattice factor is Friedman–Washington's."
- `catalog.tsv` / README verification status: ⬜ → ⚙️ (replay added).
- `review/computation-roles.tsv`: Wave 53.4 SANITY-ONLY.
- Rank 211 is about right: complete answer to a narrow MO question by a short elementary argument.
