---
id: Wave 44.1
rank: 87
path: results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 486510 (Jan 2025) open; only an empty-support refutation of the literal statement (open-math-agents, Nov 2026); min/max swapping in the spirit of Lam–Pylyavskyy cell transfer
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's wronskian_pos_iff/wronskian_zero_outside are exactly the rectangle theorem; the unformalized poset-map generalization and sharp support interval read correct; credit parameters and a citation title were fixed.
---

## 1. Statement reviewed

For m ≥ 1, a > b ≥ 0, P_c the generating function of partitions in a c×m box (Gaussian binomial
[m+c choose c]_q): [q^t] q(P_a′P_b − P_aP_b′) > 0 iff b+1 ≤ t ≤ m(a+b), and = 0 otherwise; zero
for a = b; antisymmetric. Source: MO 486510 (xiver77, Jan 2025, fetched via API; no answers):
is sgn D = sgn(n_L − n_R) for 0 < u_c < s, 0 < n_L, n_R ≤ s − u_c, where D is exactly this
coefficient with a = n_L, b = n_R, m = u_c, t = s − u_c. The entry answers it: true except at
t = n_R and t > u_c(n_L+n_R) (D = 0), now spelled out in the file. Extra (not in source): a
weighted poset-map version and its sharp support interval for unit weights.

Lean (`formalization/KiwiLean/Wave44_1.lean`): `rectangle m a` = Σ over antitone words
Fin m → Fin (a+1) of q^{size}; `wronskian P Q = X·P′·Q − P·X·Q′`; `wronskian_pos_iff` (0 < m,
b < a: positive ⇔ b+1 ≤ t ≤ m(a+b)), `wronskian_zero_outside` (b ≤ a), `wronskian_swap`,
`wronskian_diag`. This is the rectangle theorem verbatim. The 🟡 badge and SCOPES text ("entire
rectangle-partition sign classification is checked; the broader weighted poset-map
generalization is not formalized") are accurate.

## 2. Correctness

Rectangle part: Lean; read for coherence only. Read in full the parts outside Lean: (i) the
poset generalization — U = max, V = min isotone; an orientation edge x < y exists iff
U(x) > V(y), whose endpoints are both strict; agreement on edges is necessary and sufficient
for isotonicity (checked both directions); upper bounds hold automatically except where
U(x) > B(x), which forces the component; lower bounds common; positive site weights preserve
the class total, free components cancel, forced ones contribute positively. (ii) Sharp support:
isotone envelopes L, A*, B* do not change the map sets; forced ⇔ f(x) > B*(x) for some x;
F_x is the least forced first map and is feasible since A*(y) ≥ A*(x) > B*(x) for y ≥ x; the
unit-step ascent (raise a maximal non-saturated site) preserves isotonicity and forcing and
visits every total from (F_x, L) to (A*, B*). Correct. The stochastic-domination remark follows
from the class formula.

## 3. Edge cases and hypotheses

b = 0 (P_0 = 1): positivity for 1 ≤ t ≤ ma, consistent. m = 0 excluded. t = b+1 attained with
x_1 = b+1. Empty pair set when L ≰ B* (poset version) handled.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 486510 | source | opened (SE API), full question |
| Left to Solve review page lefttosolve.com/p/mo-486510 | credit for the literal-statement refutation | fetched: counterexample s = 5, u_c = 1, n_L = 1, n_R = 2 (empty support), PR 38199, 2026-11-28, Lean-checked, "the problem itself is still open". The old scope line said "(6,1,1,3)"; replaced by the parameters on the review page. Original wording: "Credits open-math-agents Lean proof of absent-support disproof (6,1,1,3); retained scope is the exact corrected feasible sign and zeros." |
| GitHub PR lefttosolve2/open-math-agents#38199 | same | could not access: github.com is not reachable from this environment |
| Lam–Pylyavskyy, arXiv:math/0609249 | related method | opened (abstract); the link label "P-partition products and cell transfer" was not the title — corrected; added math/0505273 "Cell transfer and monomial positivity" |

## 5. Prior work

Queries: arXiv API `all:Wronskian AND all:"q-binomial"`, `all:Wronskian AND all:"Gaussian
polynomials"`, `all:"cell transfer"`, `all:Wronskian AND all:partitions AND all:nonnegative AND
all:coefficients`; MO answers (none). Closest: Lam–Pylyavskyy cell-transfer positivity for
products of P-partition generating functions (total weight, not a signed fixed-total
imbalance); q-log-concavity literature not matched. NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 …/checks/replay-partition-wronskian.py`: exit 0, 0.8 s, "174420 exact coefficient signs
and zero boundaries", "50959 actual min/max classes matched the component formula" (matches
baseline). SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- 2116cdb [Wave 44.1] Fix prior-work credit and citation titles, add replay section
- (this commit) [Wave 44.1] Add review report

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column: "Credits the open-math-agents Lean-checked empty-support refutation of the literal question (Left to Solve review, s=5, u_c=1, n_L=1, n_R=2, Nov 2026); retained scope is the exact feasible sign and zeros (Lean) plus a poset-map generalization." Rank 87 looks reasonable.
