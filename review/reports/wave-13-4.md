---
id: Wave 13.4
rank: 2045
path: partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — a sortability criterion and per-length counts for every depth, and a series for unlimited depth, are in He, Zenodo 10.5281/zenodo.24668448 (created 30 Nov 2026); the algebraic generating function and automaton are not in it; Mansour–Skogman–Smith (arXiv:2401.06662v6) characterize depth-k sortability and give recursions/depth-2 generating tree only
replay: formalization/replays/check-wave13-4-cold.sh — strict eight-module cold replay, five allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (MSS v6 Cor 3.11 / Prop 3.4 for the layered characterization)
summary: The block/coloured-walk encoding with a (2k+3)-state control is a correct bijection, the first-return matrix equations give an algebraic GF for every fixed depth k, and the coefficients match an encoding-independent machine brute force through n=10 for depths 1–6.
---

## 1. Statement reviewed

Inversion sequences e (0 ≤ e_i ≤ i−1) sortable by a pop stack holding at most k distinct
values (MSS Definition 3.9; any push / pop-all moves; weakly increasing output). For each
fixed k ≥ 1, S_k(x) = Σ_n s_k(n) x^n is algebraic, given explicitly by
S_k = e_I^T (I − xEU)^{-1} E 1_acc with E = I + xUEDE over a (2k+3)-state automaton.
Unlimited depth and (r,1)-pop stacks with r ≥ 2 are not claimed.

## 2. Proof read

- **Source characterization** (MSS Cor 3.11, Prop 3.4): sortable ⇔ layered (maximal weakly
  decreasing runs τ_i with min τ_{i+1} ≥ max τ_i) with ≤ k distinct values per layer.
  Read in the source; strict decreasing subsequences of a layered word lie in one layer.
- **Layer maxima** weakly increase; equal consecutive maxima force τ_{i+1} constant and τ_i
  with a strict drop; no third equal-maximum layer. Re-derived. OK.
- **Block counts**: new maximum M = M_prev + d; the r ≤ k−1 lower values are chosen from
  {M_prev, …, M−1} (C(d,r)); drop positions among the m−1 non-initial entries (C(m−1,r));
  optional repeat layer only if r>0. OK.
- **Inversion constraint** reduces to M ≤ (current length) at each block start, i.e. walk
  height after the D-run ≥ 0; later entries are automatically admissible. OK.
- **Automaton**: checked every transition (D_j caps marks at k−1; F to H_0 or T_j; U_1 pays
  marks; R only from H_1 / F_R; accepting I, H_0, H_1, F_R; no transitions out of T_j except
  U_0/U_1, so blocks cannot end with unpaid marks). Unique decoding: R is a separate letter;
  U_0 after the last U_1 are non-drop layer entries. State count I + k + (k−1) + 3 = 2k+3;
  k=1 leaves three reachable states. OK.
- **Matrix equations**: first-step/matching-down decomposition of excursions and last-exit
  decomposition of nonnegative prefixes, with state bookkeeping: OK. Algebraicity by the
  formal implicit function theorem (Jacobian = identity at x=0): OK. Inverse (I − xEU)
  exists as a formal power series: OK.

## 3. Edge cases and hypotheses

n = 0 (empty sequence, coefficient 1); k = 1 (Catalan, MSS Theorem 3.12); repeated maxima;
blocks with r = 0 (no repeat layer). The source's "depth" counts distinct values, not
entries — the proof and the brute force both use this.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| MSS arXiv:2401.06662v6, Def 3.3, Prop 3.4, Def 3.9, Prop 3.10, Cor 3.11 | layered characterization at depth k | opened and read |
| MSS Thm 3.12 (Martinez–Savage) | depth-1 Catalan check | opened and read |
| MSS Props 3.15–3.16, §3.1 terms, §4.3, Open Questions 5.2–5.3 | prior work / scope | opened and read |

## 5. Prior work

Queries: arXiv API abs: "inversion sequences" AND "pop stack" / "pop-stack" / sortable;
"pop-stack" AND depth; Semantic Scholar citations of MSS (three citing works, none on depth-k
inversion sequences); OEIS for the depth-2, depth-3 and depth-≥5 initial terms (no
entries). MSS give recursive summation formulas for all k (Props 3.15–3.16), the depth-2
generating tree (§4.3) and say an explicit form "is even more difficult for larger values
of k"; Open Question 5.3 asks to enumerate depth-k pop-stack sortable inversion sequences.
NO-EARLIER-MATCH for an algebraic GF at k ≥ 2.

## 6. Reproducibility

Computation is SANITY-ONLY. The bundled `replay_all_depth_pop_stack.py` (5 s, PASS) only
compares the automaton with a recursion over the *same* block decomposition, so it does not
test the bijection with the machine. Added `checks/brute_force_machine.py` (17 s, PASS):
exhaustive search over all push / pop-all sequences of a depth-k pop stack, all inversion
sequences of length ≤ 8, depths 1–6, compared with the GF. A scratch C++ version of the same
brute force extended this to n = 9 and 10 (n=10: 16796, 358096, 430325, 433515, 433546,
433546 for k = 1..6, equal to the GF). The depth-2 terms agree with those printed in MSS §3.1.
Added `checks/REPLAY.md`.

## 7. Changes made

- 3918c70 [Wave 13.4] Add self-contained statement with the source's definitions
- 30a348e [Wave 13.4] Add precise prior-work credits and reproducibility section
- 3b69bd0 [Wave 13.4] Add machine-level brute-force check and REPLAY.md
- (this commit) [Wave 13.4] Add first-read review report

## 8. Open gaps and coordinator requests

None. The PROOF.md sentence "Our earlier single depth-two kernel is an independent
specialized expression" refers to no entry I could find in `catalog.tsv`; the coordinator
may want to locate or drop it. Catalog `credit_and_scope_notes` could add: "Answers the
enumeration part of MSS Open Question 5.3 for r = 1, k ≥ 2 at the level of an algebraic GF;
MSS Props 3.15–3.16 give non-closed recursions for all k."

## Addendum (11 December 2026): Zenodo comparison

Z. He, Zenodo 10.5281/zenodo.24668448 (record created 30 November 2026, 05:38 UTC, before this
repository's first commit) overlaps partly: it counts depth-$k$ sortable inversion sequences for
every $(r,1)$ stack, $r=1$ included, length by length through a transfer recursion, but gives no
generating function, so the entry's algebraic generating function is not in it. It also gives an
explicit series for the unlimited-depth case (MSS Open Question 5.2), which the catalog scope line
calls open; a replacement line is proposed in `review/notes/zenodo-compare-reviewed.md`. The
verdict and the prior-work class are unchanged.

## Ranked-closure campaign audit (2026-12-25)

Added `wave13_4_ranked_closure`, packaging the actual sortable/walk count equality, algebraicity at every positive finite ordinary depth, the explicit transfer formula, and uniqueness of the graded excursion solution. The count theorem uses actual lists filtered by the inversion predicate and executable pop-stack execution, so the generating function is tied directly to the ranked objects rather than only to an abstract encoding.

After warm-checking the legacy wrapper, the strict eight-module cold replay exited zero with five reports using only `propext`, `Classical.choice`, and `Quot.sound`. Unlimited depth and generalized stacks remain outside scope; external brute-force scripts are sanity-only. See `formalization/WAVE13-4-SCOPE.md`.
