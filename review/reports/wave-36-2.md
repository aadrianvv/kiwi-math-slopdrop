---
id: Wave 36.2
rank: 146
path: self-posed/wave-36-2-grid-path-four-turns/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: MO 495239 thread (r = 3, rational); pole-confinement test of Bousquet-Mélou–Rechnitzer 2002 / Rechnitzer 2006
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For every r ≥ 4 the bivariate GF of corner-to-corner grid Hamilton paths with no r equal compressed turns is not D-finite; the tile construction, rationality of strips and pole-confinement argument are correct, and no earlier record of the r ≥ 4 statement was found.
---

## 1. Statement reviewed

$`c_r(k,n)`$ = number of Hamilton paths of the $`k\times n`$ grid (height $`k`$) from the
upper-left to the lower-right corner whose compressed turn word avoids $`L^r`$ and $`R^r`$;
$`C_r(x,y)=\sum c_r(k,n)x^ny^k`$. Claim: for each fixed $`r\ge4`$, every
$`F_k(x)=\sum_n c_r(k,n)x^n`$ is rational and $`C_r`$ is not D-finite.

Source: MO 495239 (created 27 May 2025, fetched via the Stack Exchange API with its answer
and comments) asks the question for $`r=3`$; in the thread $`c_3(k,n)\le2`$ (Taylor's comment,
structure proved in the accepted answer). The entry is correctly labelled self-posed; the
OP's comment ("choose a restriction to achieve some type of asymptotic behavior") is the
natural motivation. Conventions (directed corner-to-corner paths, compressed turns, $`x`$
marks width, $`y`$ height) match the source. I added an explicit Statement paragraph.

## 2. Correctness

Read in full (the proof is one page):
- **Construction.** Recomputed the turn words of A, B, T (script output agrees with the
  text: each begins `RL`, A/B end `RR`, T ends `LL`, maximal runs 3). Joins: tile–tile by
  E gives no turn at the join, so runs concatenate as `RR`+`R` = `RRR`; strip–strip via
  E,S,W gives `LL`·`RR`·`L` (and the mirror `RR`·`LL`·`R`). Since the turn word of the
  assembled path is the concatenation of tile words and these join words, all runs are ≤ 3
  for every $`j,t`$; geometry and Hamiltonicity are block-local. Hence
  $`c_r(6t,6j+5)\ge2^{tj}`$ for all $`r\ge4`$, $`t`$ odd, $`j\ge1`$.
- **Radius bounds.** $`c(6t,6j+5)^{1/(6j+5)}\to2^{t/6}`$ gives radius of $`F_{6t}`$ at most
  $`2^{-t/6}`$; $`c\le4^{kn}`$ gives positive radius. Nonnegative coefficients + rational ⇒
  a pole on the circle of convergence (Pringsheim).
- **Strip rationality.** The MSO sketch is coarse but correct in substance; the standard
  transfer-matrix alternative (path fragments at the cut with end direction and turn run
  capped at $`r`$) is also stated and is the usual argument. The source itself asserts
  rationality of $`C_k`$ for $`r=3`$ by transfer matrix.
- **Non-D-finiteness.** Checked in full: write the $`\partial_x`$-operator with coefficients
  in $`\mathbb Q[x,y]`$, divide by the least power of $`y`$, so $`L_0\ne0`$; the
  $`y^k`$-coefficient gives $`L_0F_k=-\sum_{m\ge1}L_mF_{k-m}`$; induction on $`k`$ with
  pole-order comparison confines all poles of all $`F_k`$ to the zeros of the leading
  coefficient of $`L_0`$, contradicting radii $`\to0`$.
No error found.

## 3. Edge cases and hypotheses

$`r=3`$ is correctly excluded (the tiles have runs of exactly 3). Only odd $`t`$ is used,
which suffices for infinitely many heights. D-finiteness in the two-variable sense implies
the $`\partial_x`$ equation used. Note the test is in $`x`$; Rechnitzer's example
$`\sum y^n/(1-nx)`$ shows the $`y`$-direction version would need accumulation points instead.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 495239 | source question, $`r=3`$ answer | opened (API: question, answer, comments) |
| Bousquet-Mélou–Petkovšek, arXiv math/0211432 | "compare" only | abstract read; it is a different (functional-equation) non-D-finiteness proof, kept as a comparison |
| Rechnitzer, Haruspicy 2, JCTA 113 (2006), arXiv math/0406450 (added) | analogue of the singularity test | opened, §3.1 and Theorem 15 read |
| Bousquet-Mélou–Rechnitzer, Discrete Math. 258 (2002) (added) | source of Theorem 15 | reference list of Rechnitzer read; not opened |
| Büchi–Elgot–Trakhtenbrot | MSO ⇒ regular | standard, not opened |

## 5. Prior work

Queries: Zenodo (newest first) `"495239"` (0), `"triple-turn"` (0),
`Hamiltonian AND paths AND "D-finite" AND grid` (0), `"compressed turn"` (0),
`Hamiltonian AND turns AND "not D-finite"` (0), `"identical turns"` (0),
`"D-finite" AND Hamiltonian` (2, unrelated), `grid AND Hamiltonian AND turns` (13, none
relevant; 23075694 is about maximum turns of cycles), `mathoverflow AND turn AND Hamiltonian`
(1: 24774118, 3 Dec 2026, corner-to-corner path counts for MO 480706, no turn restriction,
unrelated), `"non-D-finite" AND paths` (3, unrelated). arXiv API: Hamiltonian paths + turns +
grid (1, complexity paper), `"D-finite" AND Hamiltonian` (0), Hamiltonian paths + generating
function + grid (0), `"not D-finite" AND Hamiltonian` (0). Web search on the statement: only
turn-maximisation papers (arXiv 2007.08800) and fixed-width transfer-matrix enumeration of
grid Hamilton cycles; none treats turn-restricted paths or D-finiteness. MO search
"hamiltonian turns grid": only 495239 and unrelated questions; no linked questions.
Classification NO-EARLIER-MATCH. The ingredients (fixed-height rationality, pole
confinement) are standard and are now credited; the tiles are the new part.

## 6. Reproducibility

`python3 self-posed/wave-36-2-grid-path-four-turns/checks/grid_four_turns.py` → exit 0,
0.02 s, last line `114 assembled paths checked` (matches baseline). Code read: checks tile
Hamiltonicity, endpoints, turn-word ends and runs < 4, then assembles 114 tilings. The proof
does not depend on it (finite strings checkable by hand): SANITY-ONLY. Reproducibility
section added to the proof file.

## 7. Changes made

- ea7b82b [Wave 36.2] Add statement, prior-work credit and replay section

## 8. Open gaps and coordinator requests

None mathematical. Optional catalog credit column: "Self-posed variant of MO 495239 (r = 3 rational there). Pole-confinement test: Bousquet-Mélou–Rechnitzer 2002, Rechnitzer 2006 (Haruspicy 2)." Rank 146 is plausible for a self-posed result; no change requested.
