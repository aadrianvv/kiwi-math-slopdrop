---
id: Audit C3
rank: 59
path: self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NEW-EXTENSION — sharpens Bogdanov's 3N/4 answer to MO 150906 (2013) to the exact constant 81215/144144 with equality classification
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean proves the sharp bound and equality classification from the premise Certificate (two finite predicates); the bundled exact-integer verifier discharges them and its constants/formulas match the Lean predicates item by item; replay passes. Edits add the MO quote, label-model equivalence, the Lean premise note, a fixed replay command and a fixed link.
---

## 1. Statement reviewed

Connected simple graph $G$, $n=|V|\ge2$, iid uniform $[0,1]$ labels (equivalently a uniform
random bijection to $\{1,\dots,n\}$; only the order matters, ties have probability 0); $X$ =
number of vertices that are the maximum of some closed neighborhood (= number of distinct
maximum values). Claim: $\mathbb E X/n\le Q=81215/144144$, equality iff $G$ is a cycle $C_k$,
$k\ge5$, with three leaves on each cycle vertex. Source MO 150906 (fetched via the Stack
Exchange API; mathoverflow.net itself refused the fetch): asks for some $c$ with
$\mathbb E\le cN$. Only answer (I. Bogdanov): $3N/4$, "Surely this estimate is quite rough".
The entry is correctly classified as a self-posed sharp follow-up; $n\ge2$ is needed ($K_1$).

Lean: `KiwiLean.AuditC3.sharp_ratio_iff (cert : Certificate)` — for connected `G` with
`2 ≤ card V`, `expectedDistinct G / n ≤ 81215/144144` and equality ↔
`∃ k ≥ 5, threeLeafCycle k ≃g G`. `expectedDistinct` is the integral over $[0,1]^V$ of the
number of vertices chosen as the strict maximum of some closed neighborhood. This is exactly
the claim. `Certificate := ∃ table, LowProfileCertificate table ∧ MediumProfileCertificate table`
(the latter is `MediumNumericCertificate sharpRat (degreePotential table)`).

## 2. Correctness

Lean covers the reduction, the high-degree case (d≥40), stars/K2, global cancellation and the
equality analysis (per `checks/LEAN-REPLAY.md` and `formalization/SCOPES.md`; not rebuilt). The
non-Lean part is the claim that `verify.py` checks exactly the Lean predicates. Compared item by
item: thresholds `T` = Lean `threshold` (43658, 49631, 58619, 65078 /10^5, 2/5, 1/5, 2/25);
Python `h` = Lean `highRisk`; cost for e≥40 (`−h(d)`) and the symbol-41 charge
`min_{11≤e≤39}` = Lean `degreePotential` / `lowCost` (`inf'` over `Icc 11 39`); low exact value
formula = Lean `exactGroupValue`; alphabet {2..10,40,41} = `LowCode`, envelope 41→11; unique tie
(5,3,(5,5)) as recorded in Lean. Medium: `S=2^384` = `mediumScale`, `N=256` = `mediumTerms`,
degrees 2..40 = `mediumDegrees`, damping D = d (l>0) or d+1 (l=0) = `mediumDamping`, reference
polynomial = `mediumReferencePoly`, tail bound and the `N(C+1)` rounding term = `replayLogUpper`,
margin formula = `replayMediumMargin`. No mismatch found. Hand checks: the l>0 group formula
(leaf wins integrate to l/(l+1)), the d≥40 bound ((m+1)h(d)≤t^{41} with t<2/3), and the equality
group value $3/2+3/4+\int(1-x)^3(2x^5-x^{10})=4Q$ (SymPy, exact). Monte Carlo (10^5 trials) for
$C_k$+3 leaves: 0.5631, 0.5637, 0.5639, 0.5635 for k=3..6 vs Q≈0.56343 (consistent; the strict
loss for k=3,4 is below MC resolution and is proved in Lean). The bundled independent audit in
`supporting/` reaches the same conclusion.

## 3. Edge cases and hypotheses

n=1 excluded (ratio 1). K2 ratio 1/2; stars ≤ 9/16 < Q. Connectedness is used only to make the
core of an extremal graph a cycle. Medium margin minimum 0.001104 at (39,3) — not near zero.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| MO 150906, Bogdanov answer | source, 3/4 prior bound | fetched via SE API; quote added to file |
| lefttosolve2/open-math-agents `statements/mo-150906.lean` @f0dceab | prior formal statement | raw file fetched: permutation labels, distinct max values, `∃ c>0`, `sorry` — as described |

## 5. Prior work

Queries (web search): "expected number of distinct closed neighborhood maxima random labeling
connected graph sharp constant"; "\"local maxima\" closed neighborhoods random labels connected
graph \"3/4\" mathoverflow 150906"; "\"neighborhood maxima\" OR \"closed neighborhood maximum\"
… \"81215\" OR \"0.5634\"". Hits concern peaks (local maxima, expected count
$\sum 1/(\deg v+1)$; Burdzy–Pal arXiv:1606.08025, 1708.03825) — a different statistic. No sharp
constant found. GitHub code search is not reachable from this environment (raw file fetch works).
`NEW-EXTENSION`: adds the exact constant and equality cases to Bogdanov's coarse bound. The
section was renamed "Prior work and what is new" with a one-sentence statement of the addition.

## 6. Reproducibility

`python3 -I self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/checks/verify.py`:
exit 0, 16.9 s (baseline 77.5 s), output identical to `checks/REPLAY.txt`
(125950 low types, unique tie (5,3,(5,5)); 744 medium types, margin > 11040/10^7 at (39,3);
`Sharp value: 81215/144144`). THEOREM-CRITICAL (discharges the Lean premise). The file's replay
line (`python3 verify.py`) was corrected; a broken link in `checks/REPLAY.txt` fixed.

## 7. Changes made

- 13b7336 [Audit C3] Add source quote, Lean premise note and fixed replay command
- abcfaf0 [Audit C3] Rename prior-work section and state what is new

## 8. Open gaps and coordinator requests

None. Lean statement matches the claim. The header still points to the Wave 48.2 history
(superseded per EXCLUSIONS.md) — harmless. Rank 59 reasonable.

## Addendum (25 December 2026): unconditional strict cold closure

A fresh semantics audit confirmed that `expectedDistinct` integrates the actual number of strict closed-neighborhood maximizers under independent uniform continuous labels, and that the equality witness is an actual graph isomorphism to `threeLeafCycle n` for `n ≥ 5`. The final `sharp_ratio_kernel` has no `Certificate` premise: `checkedCertificate` supplies both finite certificates locally.

The strict source-hashed 127-module cold replay rebuilt all 93 medium-certificate batches and the complete low-certificate tree from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 79 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`; the whole-closure scan found no `sorry`, `admit`, `native_decide`, or custom axioms. See `formalization/AUDIT-C3-SCOPE.md` and `formalization/replays/check-audit-c3-cold.sh`.
