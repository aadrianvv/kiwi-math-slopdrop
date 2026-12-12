---
id: Wave 38.1
rank: 84
path: results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Wiesner's conjecture (MO 513835, Aug 2026) unanswered on MO; parallel independent work (FlareZ123/sniper, Dec 8 2026) noted by the entry, not inspectable
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean kernel-checks a 155-element commutative medial magma with r(S) ≤ 76 < 77, refuting the conjecture exactly as stated; the unformalized 1,210-element bound 602 and the r(S)/|S| → 0 family were read in full and are correct; only source, credit and replay documentation were added.
---

## 1. Statement reviewed

(a) A commutative medial magma on 155 elements with r(S) < ⌊154/2⌋ = 77; (b) one on 1,210 elements
(3-spaces of F₃⁵) where every unrestricted row matching has size ≤ 602 < 604; (c) for every prime
power q the analogous magma on 3-spaces of F_q⁵ has max row matching ≤ (q+1)M + v = O(N/q).
Source: MO 513835 (Wiesner, 2 Aug 2026, fetched): r_S(a,b) = largest matching of pairs with
x ≠ b, y ≠ a, ax = by, distinct x's and y's; conjecture r(S) ≥ ⌊(n−1)/2⌋ for commutative medial
magmas of order n ≥ 1; "Can we find a counterexample?". The entry refutes it and states it does not
transfer to the semigroup / self-distributive / poset variants — scope line accurate.

**Lean.** SCOPES.md row → `Wave38_1Finite.lean` (`finite_counterexample`: ∃ mul on Fin 155,
commutative, medial, and for a ≠ b no embeddings l, r : Fin 77 ↪ Fin 155 with l i ≠ b, r i ≠ a and
mul a (l i) = mul b (r i)) — exactly the source's r(S) < 77 with its exclusions. `Wave38_1.lean`
(`counterexample_of_table`): for any table on Fin 1210 with the four finite premises (symmetric,
values < 121, zero on pairs < 121, histogram overlap ≤ 484), the magma is commutative, medial, and
has no unrestricted matching of size 604 — a hybrid (premises from the Python script). Asymptotic
family not in Lean. Badge 🟡 and the "Checked scope" text are accurate. No mismatch.

## 2. Correctness

Read in full (non-Lean parts): construction (all products in T, T·T = t0 ⇒ both sides of the medial
law are t0); matching = Σ_c min of the two row histograms (disjoint complete bipartite blocks);
common non-t0 output ⇒ point of W = a∩b ⇒ x meets W; T×T modification raises the overlap by at
most |T| (only t0's multiplicities grow, each by ≤ |T|). Recomputed q = 3 counts: v = 121,
N = [5,3]₃ = 1210, [4,2]₃ = 130, [3,1]₃ = 13, union 4·130 − 6·13 + 4·13 − 13 = 481, so ≤ 602.
Asymptotics: v·M = N·s, (q+1)M/N = (q+1)s/v ~ 1/q, v/N ~ q⁻²; injection P → S exists since v < N.
The exclusion argument (a·b = b·a removes one from the same output in both rows, so the
restricted maximum is exactly overlap − 1) — OK. 155-element certificate: Lean (coherence only).

## 3. Edge cases and hypotheses

The least-point rule also covers a = b (a∩a = a). For q = 2 the least-point construction gives
93 > 77 (script run), so the analytic family is only claimed for q = 3 and asymptotically; the
155-element example rests on the checked certificate. "Arbitrarily large" is along N = [5,3]_q.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 513835 (Wiesner 2026) | definitions, conjecture | opened (API); 0 answers |
| Related MO 480381, 504069, 513823, 513565 | separate variants | titles/answer counts via API |
| Parallel work FlareZ123/sniper (Dec 8, 2026) | header notice | **not verified**: repository README fetched via raw.githubusercontent.com, but no record for MO 513835 located (GitHub directory listing/search unreachable) |
| Gaussian binomial counts | q=3 numbers | recomputed |

## 5. Prior work

Queries: MO API (question, answers, comments, linked questions, the asker's 35 most recent
questions); web search "Wiesner conjecture medial entropic magma counterexample union-closed sets
r(S) floor (n-1)/2" (only union-closed literature); Left to Solve page for mo-513835 (404). No
counterexample found anywhere public. `NO-EARLIER-MATCH`; the entry itself discloses parallel
independent work and claims no priority.

## 6. Reproducibility

`python3 checks/medial_magma_matching.py` (and with argument `3`): exit 0, 1.0 s, `q=3;
elements=1210; output alphabet=121; unrestricted maximum=484; source maximum=483`. With `2`:
`… unrestricted maximum=93; source maximum=92` (not a counterexample; now documented).
`python3 checks/medial_magma_q2.py`: exit 0, 0.05 s, `Explicit 155-element certificate;
unrestricted maximum 77 source maximum 76`. Code read: exact rref enumeration of subspaces, bit
masks, overlap summed over W ∪ {t0} (all possible common outputs), certificate validity (T·T ↦ 0,
other colours inside the intersection) checked entry by entry; the "== 77" assertion is computed,
not assumed. Role MIXED: the 155 certificate is theorem-critical (and in Lean), the 1210 bound is
analytic with the script as sanity (484 is used as a Lean premise).

## 7. Changes made

- b40f8c4 [Wave 38.1] Add source statement, prior-work heading and replay documentation
- (this commit) [Wave 38.1] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. The parallel-work notice could not be verified from this environment; the
coordinator may wish to confirm the FlareZ123/sniper record and date. Rank 84 looks reasonable.
