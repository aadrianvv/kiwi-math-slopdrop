---
id: Wave 51.7
rank: 13
path: results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — source gives 41 ≤ I(4) ≤ 45 (Lemma 4.2, S*(4)=41); conjecture still open in Ortega's June 2026 thesis
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: I(4)=41<45=S(4) is correct for the source's exact definition; the theorem-critical finite obstruction (no sum-free 4-colouring of 4..164) was confirmed by the bundled search, by an independent z3 SAT encoding (added), and the lower colouring re-verified; Conjecture 6.4 fails at r=4.
---

## 1. Statement reviewed

With $I(r)=\inf\{T:$ every $r$-colouring of the real interval $[1,T]$ has $x,y,z\in[1,T]$ of one colour with $x+y=z\}$ ($x=y$ allowed, arbitrary colourings) and $S(r)$ the usual Schur number ($S(4)=45$), $I(4)=41$. Hence Conjecture 6.4 of Aragão–Chapman–Ortega–Souza ("For all $r$, we have $I(r)=S(r)$", arXiv:2311.18742v2 §6.3; Combinatorica 45(6) (2025) art. 64) is false, first at $r=4$ (equality holds for $r\le3$ by the source's Lemma 4.3).

## 2. Proof read

- Definitions checked verbatim against arXiv v2 §4.1 (displays for $S(r)$, $I(r)$), §4.2 ($S^*(r)$, Lemma 4.2), §6.3 (Conjecture 6.4). Summands may coincide in both $S$ and $I$ (consistent with $S(4)=45$). The bundled checks use the same convention. OK.
- Upper bound reduction: no sum-free 4-colouring of integers $4..164$ ⇒ every 4-colouring of $[1,41]$ is non-sum-free on the grid $\{k/4\}$ ⇒ $41$ is in the defining set ⇒ $I(4)\le41$. OK; this step was implicit in the file and is now written out. No assumption of piecewise-constant colourings is involved.
- Lower bound: floor colouring of $[1,41)$ from an $S^*$-witness on $[1,40]$, as in the source's Lemma 4.2; witness re-verified independently (also on grids of mesh $1/2,\dots,1/8$), and it is the instance $x=y=z=t=u=v=R$, $w=s=B$ of the source's (4.7). The lower bound is prior (source §4.2 and Theorem 6.3 with $r=3,t=1$: $2\cdot14\cdot2-14-2+1=41$). Fixed wording "colour $j$" → "the colour of $j$". OK.
- Layered search (quarter-grid program), read line by line: integer level enumerates sum-free 4-colourings of $[1,41]$ with first-appearance canonical colours (valid symmetry reduction; 64-bit sum masks only need bits $\le41$); half level (grid $[2,82]$) and quarter level ($[4,164]$) extend to odd points with unary constraints (colour of $2x$) and pairwise constraints (colour of $y-x$ when $y-x\ge$ lower end; colour of $x+y$ when $\le$ upper end), which is exactly the list of equations involving an odd point; DFS with MRV and forward checking is complete (empty-domain detection may be deferred but never skips a branch); 128-bit masks with 40 and 80 odd positions. Asserted counts 74484 / 10496 / 0 reproduced. The $[2,84]$ program is analogous (65901 even colourings, all rejected). OK.

## 3. Edge cases and hypotheses

$x=y$ triples included in all encodings (two-literal clauses in z3). The grid points are a subset of $[1,41]$ including both endpoints. Control instances: $[4,163]$ (quarter grid of $[1,41)$) SAT, $[1,44]$ SAT, $[1,45]$ UNSAT — so the z3 encoding is neither vacuous nor too weak. Colour symmetry breaking in z3: only "colour of $a$ is 0".

## 4. Cited results

| Citation | What is used | How verified |
|---|---|---|
| Aragão–Chapman–Ortega–Souza, arXiv:2311.18742v2: §4.1 defs, Lemmas 4.1–4.3, §4.2 ($S^*(4)=41$, (4.7)), Thm 6.3, Conj. 6.4 | definitions, prior lower bound, the conjecture | opened and read (arXiv v2 PDF). Journal publication data from Crossref (Combinatorica 45(6), art. 64, Dec 2025); the journal text is paywalled, so the journal's conjecture number was not checked |
| $S(4)=45$ (Baumert; Golomb–Baumert 1965) | only $S(4)\ge45$, witnessed by bundled colouring | witness verified; reference not opened |
| Ortega, PhD thesis, UPC, June 2026 (doi 10.5821/dissertation-2117-474685) | the conjecture is still stated open (Conjecture 3.25) | opened and read the relevant section |

## 5. Prior work

Queries: arXiv API (author search Aragão/Ortega); web search "interval Schur number I(4) = 41 continuous Schur real interval colouring"; OpenAlex citing works of the Combinatorica paper (5 found: product Schur triples, random integer sets, subsequence sums, sums-equal-products bounds, Ortega's thesis) — none determines $I(4)$; checked arXiv:2511.20528 (2-colour continuous Rado numbers; not relevant). Ortega's June 2026 thesis restates the conjecture as open. Classification NO-EARLIER-MATCH. Public AI-proof repositories on github.com were not searched in this review.

## 6. Reproducibility

THEOREM-CRITICAL: the finite UNSAT on $4..164$. Commands run from the clean worktree (shared machine, load average ~9–12):
- `check-interval-schur-quarter.cpp` (g++ -O3): `UNSAT scaled [4,164]. Integer restrictions 74484; half-grid colorings 10496; quarter-grid completions 0. Half/quarter nodes 3686683/971661.` — 2.0 s. PASS.
- `check-interval-schur.cpp`: `UNSAT on scaled integer interval [2,84]: 65901 valid canonical even colorings, all rejected (3195444 odd search nodes)` — 1.5 s. PASS.
- `check-interval-schur-lower.py`: passes.
- Independent method (my own encoding, scratch, then bundled as `checks/check-interval-schur-z3.py`): z3 `QF_FD` on the direct CNF. Scratch run: $[4,164]$ unsat (60 s), $[2,84]$ unsat (77 s), $[4,163]$ sat with verified model (6 s), $[1,44]$ sat, $[1,45]$ unsat (47 s). Bundled replay `python3 checks/check-interval-schur-z3.py`: `[4,164] ... unsat`, `[2,84] ... unsat`, `[4,163] ... sat`, `ALL AS EXPECTED` (7 min wall / 2 min CPU under load). PASS.
- A third, naive chronological backtracking (scratch only, no bitmasks, direct triple checks): `[4,164] K=4: UNSAT (nodes 2137234017)` in 6m40s CPU (17 min wall under load); the same program returns SAT on the controls `[4,163]` and `[1,44]`. Not bundled (too slow to be a convenient replay); source kept in the reviewer's scratch space only.

Added `checks/REPLAY.md` (commands, expected output, runtimes, coverage notes) and a Reproducibility section in the proof file.

## 7. Changes made

- 8e0d6da [Wave 51.7] Add source definitions and the reduction from the grid to I(4)
- 9e85d73 [Wave 51.7] Add precise prior-work credits
- 6b7faf1 [Wave 51.7] Add independent z3 replay of the obstruction and REPLAY.md
- (this report) [Wave 51.7] Add first-read review report

## 8. Open gaps and coordinator requests

None. Catalog row is accurate; optional refinement of `credit_and_scope_notes` for `Wave 51.7`: "Aragão–Chapman–Ortega–Souza (Combinatorica 2025; arXiv:2311.18742v2) define I(r), prove S*(r) ≤ I(r) ≤ S(r) (Lemma 4.2) and S*(4)=41, so 41 ≤ I(4) ≤ 45 is prior; retained contribution is the matching upper bound I(4) ≤ 41 (exhaustive quarter-grid obstruction, independently confirmed by SAT), refuting Conjecture 6.4 (arXiv numbering)."
