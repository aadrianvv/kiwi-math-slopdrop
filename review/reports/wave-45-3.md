---
id: Wave 45.3
rank: 1855
path: results/enumerative-combinatorics/wave-45-3-unique-erdos-szekeres-positions/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 91959 unanswered; Seidenberg rank labelling, Romik EES, Myers are background
replay: formalization/replays/check-wave45-3-unique-positions.sh — strict seven-module cold replay, 15 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The band criterion, realizing construction and O(n^4) exact count of position sets answering MO 91959 are Lean-checked with statements matching the writeup; edits added the question's definitions, primary citations and a coverage/replay note.
---

## 1. Statement reviewed

$N=n^2+1$. A permutation of $[N]$ is extremal if it has exactly one monotone subsequence of
length $n+1$. Positions $e_1<\dots<e_{n+1}$ are realizable iff some extremal permutation has
that subsequence there iff $\exists c\in[1,n]$ with
$(c-1)\min(a,n)\le e_a-a\le n(c-1)+(n-c)\max(a-2,0)$ for all $a$; the number of realizable
sets is $\sum_c F(c,c)-\sum_{c<n}F(c+1,c)$, computable in $O(n^4)$ arithmetic operations.
Source MO 91959 (WangYao, 2012-03-22, 0 answers; opened via the Stack Exchange API) asks
exactly this count ("the number of such $E$s having an extremal permutation"); its example
$\{1,2,3,8\}$ and the comment's non-example $\{1,2,3,9\}$ ($n=3$) agree with (1).

**Lean statement** (`formalization/KiwiLean/Wave45_3Support/`):
`monotone_position_characterization (hn : 0 < n) (e : Fin (n+1) ↪o Fin (n*n+1)) :
UniqueMonotoneAt e ↔ ∃ c : Fin n, Bounds c e`, where `UniqueMonotoneAt e` = there is a
permutation π with π∘e strictly monotone (either direction) and every strictly monotone
length-(n+1) subsequence equal to e; `Bounds` uses `Lower c r = min(r+1,n)·c`,
`Upper c r = n·c + (r−1)·(n−1−c)` (0-indexed, truncated subtraction) — identical to (1)
after $c\mapsto c-1$, $a\mapsto r+1$. `count_unique_positions` states the card of the
subtype equals $\sum_c(\text{tab}(c,c)-[c>0]\,\text{tab}(c,c-1))$, the file's formula;
`countRolling_correct` and `countArithmetic_quartic` (≤ 47 n⁴ scalar operations) cover the
complexity claim. The ✅ badge and SCOPES "Checked scope" text are accurate; the scope note
correctly excludes the rectangular and asymptotic companions.

## 2. Correctness

Basis `Lean` for the ranked claim: proof text read for coherence with the Lean statement only.
The two companions (rectangular extension, asymptotic 1/2) are outside the ranked claim and
not formalized: read for coherence. Checked in full the reduction of (1) to
$\lfloor X_n\rfloor+\lfloor Y_n\rfloor\ge n-1$ (lower bounds = first-$a$ gap averages,
upper bounds rewrite as last-$(n+2-a)$ averages $\ge n-c$, $a=1$ redundant). The
concentration/coupling estimates were not checked in detail. Numerically $A_n/\binom{n^2+1}{n+1}$
rises 0.233 (n=3), 0.406 (n=10), 0.451 (n=20), consistent with a limit 1/2.

## 3. Edge cases and hypotheses

$n=1$: count 1 (any 2-permutation), matches. $n\ge1$ required (Lean `0 < n`). Both
orientations of monotonicity included (Lean definition uses `StrictMono ∨ StrictAnti`).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 91959 | question, examples | opened (API: body + comments) |
| Seidenberg 1959 (rank labelling) | classical labelling | standard; citation added |
| Romik, DMTCS (Permutations with short monotone subsequences) | background | landing page opened |
| Myers, EJC 9(2) R4 | background | landing page opened |
| Dvoretzky–Motzkin cycle lemma (companion only) | cycle lemma | Dershowitz–Zaks TM-271 opened; it cites D–M 1947; primary citation added |

## 5. Prior work

Queries: web "permutation of length n^2+1 with exactly one monotone subsequence of length n+1
positions characterization"; arXiv `abs:"Erdos-Szekeres" AND abs:unique AND abs:monotone`,
`abs:"unique longest increasing subsequence"` (hits: 2003.10640, 2303.02808 — pattern-avoiding
classes with a unique LIS, unrelated question), `abs:"Erdős-Szekeres" AND abs:"exactly one"`,
`abs:"minimum number of monotone subsequences"`; checked arXiv 2608.09770 (caged
subsequences, unrelated) and Bóna 2101.00332 (exactly one copy of a decreasing pattern,
different question). No position-set characterization or count found. The header's claim
about a prior Lean treatment of the $n=2$ first-position case in a public agent repository
could not be checked: GitHub search not reachable from this environment. NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 results/…/checks/replay-unique-es-positions.py`: exit 0, 4.3 s, last line
`n=1..20: [1, 4, 49, 1511, 68776, 3511745, …]`, same as `replay-baseline.tsv`. It checks
criterion vs. count, construction validity, and (n ≤ 4) agreement with a grid-word
enumeration — not a brute force over all permutations, but Lean covers the claim, so
SANITY-ONLY. Command and expected output added to the proof file.

## 7. Changes made

- e4ee345 [Wave 45.3] Restate the MO question; credit Seidenberg and Dvoretzky-Motzkin; record Lean coverage
- b39d84d [Wave 45.3] Fix self-reference ID in the asymptotic companion

## 8. Open gaps and coordinator requests

None. The catalog scope/credit text is accurate except that the open-math-agents prior-Lean
remark is unverified by this review (kept as is). The current `integration/ranking.tsv` assigns rank 1855.

## Ranked-closure campaign audit (2026-12-25)

Re-checked the actual order-embedding and `UniqueMonotoneAt` definitions against the ranked question.
They count sorted position sets and exclude every second increasing or decreasing subsequence.
Added `Wave45_3Closure.lean`, whose `wave45_3_ranked_closure` conjoins the two-direction characterization,
exact position-set count, executable rolling-count correctness, and explicit `47*n^4` arithmetic bound.
The strict seven-module cold replay checks source hashes, uses warnings as errors and `--error=hasSorry`,
and reports only `propext`, `Classical.choice`, and `Quot.sound` in all 15 axiom audits.
