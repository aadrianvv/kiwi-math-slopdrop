---
id: Wave 59.2
rank: 1855
path: results/enumerative-combinatorics/wave-59-2-nested-binomial-log-concavity/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — same theorem in a later record, He, Zenodo 10.5281/zenodo.25040500 (created 10 Dec 2026, after this collection's public release); MO 468413 (2024) poses it; standard Toeplitz/Cauchy–Binet convolution tools
replay: formalization/replays/check-wave59-2-nested-binomial.sh — strict three-module cold replay, 24 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Log-concavity without internal zeros of the binomial-basis coefficients of C(C(n,t),d), the main question of MO 468413, is Lean-checked with a statement matching the writeup; edits quote the question, delimit the clauses not addressed, add a prior-work section and fix an ID reference.
---

## 1. Statement reviewed

For integers $t,d\ge1$, define $A_{t,d,k}$ by $\binom{\binom nt}d=\sum_kA_{t,d,k}\binom nk$.
Then $k\mapsto A_{t,d,k}$ is nonnegative, log-concave and has no internal zeros. MO 468413
(CHUAKS, 2024-04-05, 0 answers; opened via the Stack Exchange API) asks verbatim "It appears
that the integral nested coefficients $A_{t,d,k}$ are unimodal and in fact log-concave. …
Is this always true?" — exactly this. The post's other clauses (real-rootedness of $f_{t,d}$
for even $t$, palindromicity/log-concavity of shifted $h_{t,d}$, higher nesting) are not
claimed; the file now says so. Catalog/header scope is accurate.

**Lean statement** (`formalization/KiwiLean/Wave59_2.lean`): `nested_binomial_coefficients
(t d) (ht : 1 ≤ t) (hd : 1 ≤ d) : (∀ n, ∑_{k≤n} C(n,k)·nestedCoeff t d k = C(C(n,t),d)) ∧
LogConcave (coeffZ t d)`, with `LogConcave` = nonnegative ∧ convex support ∧
$a_{i-1}a_{i+1}\le a_i^2$ for all $i\in\mathbb Z$, and `chooseEval_injective` giving
uniqueness of the binomial-basis representation (so `nestedCoeff` are the $A_{t,d,k}$). This
is the entry's theorem; the ✅ badge and SCOPES text are accurate (support, normalized and
strict versions also checked).

## 2. Correctness

Basis `Lean`. Read the writeup for coherence with the Lean statement: the add-an-edge
recurrence matches Lean's `nestedCoeff` recursion through `addEdge`; the comparison lemma is
the route Lean formalizes. Not re-read line by line.

## 3. Edge cases and hypotheses

$t=1$: $A_{1,d,k}=\delta_{k,d}$, trivially covered ($1\le t$ in Lean). $d\ge1$ required; $d=0$
gives the constant 1 (also trivially log-concave, not claimed). Support $[k_0,td]$ with $k_0$
the least $k$ with $\binom kt\ge d$ — Lean `coeffZ_support`.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 468413 and comments | definition, conjecture, covering interpretation | opened (API: body, comments) |
| Brenti 1989 / Stanley 1989 (added) | convolution of log-concave sequences via TP2 Toeplitz | standard; Lean proves the needed instance |
| Wave 57.5 (repository) | shifted clauses, for scope delimitation | read header only |

## 5. Prior work

Queries: web "log-concave number of labeled graphs with m edges and no isolated vertices as a
function of number of vertices" (found OEIS A276639/A054548-type triangles, Pappe 2412.19783
on edge grading — different), web "\"nested binomial\" coefficients binomial basis log-concave
proof uniform hypergraphs covers"; arXiv `abs:"no isolated vertices" AND abs:"log-concave"`,
`abs:"binomial basis" AND abs:"log-concave"` (2605.25271, 2611.24563: Chern-class
coefficients, different objects), `abs:hypergraphs AND abs:"log-concave" AND abs:isolated`,
`all:"nested binomial"`; OEIS searches for the rows 3,3,1,16,30,15,15,135,… (no match). No
proof of the MO conjecture found. GitHub (the header's open-math-agents remark) not reachable
from this environment. NO-EARLIER-MATCH.

## 6. Reproducibility

No bundled script. The file mentions a forward-difference check (104,400 inequalities,
2 ≤ t,d ≤ 25) that is not bundled; it is SANITY-ONLY and superseded by Lean — now stated in
the file. Lean not built (per brief).

## 7. Changes made

- 4886c58 [Wave 59.2] Quote the MO question and its other clauses; add prior-work section; fix Wave 57.5 reference

## 8. Open gaps and coordinator requests

None. Optional `ARCHIVE-REQUESTS.md` item: the forward-difference check script mentioned in
the scope audit is not bundled (low priority, Lean covers the claim). Rank 49 fine.

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.25040500 (record created 10 December 2026, 23:09 UTC, after this
collection's public release at 07:26 UTC) states the same theorem, including the normalized and strict interior
inequalities, with the same marked-edge recurrence and moving-weight comparison. The verdict is
unchanged; the prior-work class is now KNOWN-RESULT. The comparison is recorded in `review/notes/zenodo-compare-reviewed.md`.

## Ranked-closure campaign audit (2026-12-25)

The current `integration/ranking.tsv` assigns rank 1855. Re-auditing the actual statements found a
scope gap in the older formalization: `nestedCoeff` was rational-valued and integrality was not proved.
Added `nestedCoeff_integral`, which isolates the last term in the triangular evaluation identity and
uses strong induction to produce an integer witness for every coefficient. Added `nestedCoeff_unique`
and packaged evaluation, uniqueness, integrality, nonnegativity, interval support, and all adjacent
log-concavity inequalities as `wave59_2_ranked_closure`.

The former warm replay was replaced by `formalization/replays/check-wave59-2-nested-binomial.sh`.
It rebuilt all three local modules from empty local oleans with warnings as errors and
`--error=hasSorry`; all 24 reports use only `propext`, `Classical.choice`, and `Quot.sound`.
