---
id: Wave 50.3
rank: 125
path: results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — Xu–Yan arXiv:2609.18429 Thm 5.3 (nine squares) and Problem 5.8; no later paper revisits T
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact contraction certificate for an eight-square real bilinear decomposition of Xu–Yan's T is correct and replays (both the bundled check and the Lean-premise replay), answering Problem 5.8 negatively; fixes were a reference to unbundled discovery scripts and missing replay commands.
---

## 1. Statement reviewed

T(x,y) = Σ_{i,j≤4} x_i²y_j² + 2(x₁x₂y₃y₄ + x₁x₃y₂y₄ + x₁x₄y₂y₃ + x₂x₃y₁y₄ + x₂x₄y₁y₃ + x₃x₄y₁y₂) is a
sum of eight squares of real bilinear forms in (x,y) ∈ R⁴×R⁴; hence SOS(T) ≠ 9. Source: Xu–Yan
arXiv:2609.18429v1 (opened): (40)–(41) define T (the entry's formula matches (41) term by term),
Theorem 5.3 gives nine squares, Problem 5.8 asks "Is it true that SOS(T) = 9?". The entry answers
that yes/no question exactly; it does not claim SOS(T) = 8. Header/scope accurate.

Lean (`formalization/KiwiLean/Wave50_3.lean`, statement read): `eight_squares_of_coefficients`
(coefficient identities ⇒ polynomial identity) and `eight_real_squares_of_certificate`: given
polynomial forms a in displaced coordinates with X_k − (coefficient a k − targetCoeff k) = b_k +
Σ l_{k,i}X_i + Σ q_{k,p}X_{p₁}X_{p₂} and the bounds |b_k| ≤ 10⁻¹², Σ|l_{k,i}| ≤ 10⁻¹⁰, Σ|q_{k,p}| ≤ 65000,
conclude ∃ z : Fin 8 → Cell → ℝ with target = Σ_t (bilinear (z t))². `targetCoeff` matches (41) in
the (i≤k, j≤l) basis. The conclusion is the entry's theorem; the premises for the specific
certificate are checked by the external Python replay, as the 🟢 badge and the SCOPES text state.
Not a mismatch; note only that Lean uses a right-preconditioned parametrization a = c + Mw while
the proof text and bundled check use the left-preconditioned map v ↦ v − MF(v).

## 2. Correctness

Uncovered by Lean: the external premise check and the bundled Krawczyk-type argument. Read in
full: 16×8 unknown array, 28 fixed zeros from the pivot pattern, 100 unknowns vs 100 coefficient
equations (10 x-pairs × 10 y-pairs); the bounds beta = ‖MF(c)‖, eta = ‖I − MF′(c)‖ (scalings D³ and D²
checked in the code), Lipschitz bound ‖F′(v) − F′(c)‖∞ ≤ 2rC (each ordered pair contributes at most
2r to a row; diagonal pairs included), self-map ‖Φ(v) − c‖ ≤ beta + Lr < r, invertibility of M from
eta < 1. All integer/Fraction arithmetic; no floats. Correct.

## 3. Edge cases and hypotheses

Uses real (not rational) forms — the fixed point is only known to exist in the box. The entry
correctly states that a failed rank-seven fit is no lower bound and does not claim SOS(T) = 8.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Xu–Yan arXiv:2609.18429 (40)–(41), Thm 5.3, Prop 5.4, Problem 5.8 | source | opened PDF, §§5.3–5.6 read |
| Banach fixed-point theorem | existence | standard |

## 5. Prior work

Queries: arXiv API abs:"second-order Zarankiewicz" (6 papers, 2608.30555–2611.13858), abs:"SOS rank"
AND biquadratic (12 papers, titles scanned), abs:"bi-quadratic" AND "SOS rank". Grepped the four
papers after Xu–Yan (2609.20071, 2610.04448, 2610.22875, 2611.13858) for Problem 5.8, the arXiv id,
"nine/eight squares": they cite Xu–Yan only for z₂ values; none treats T. `NO-EARLIER-MATCH`.

## 6. Reproducibility

THEOREM-CRITICAL. `python3 checks/check-sos-T-rank-eight.py` (entry directory): exit 0, 0.07 s,
prints the two expected lines (baseline: exit 0, 0.1 s). `python3 formalization/replay/wave50_3.py
<…>/checks/rank-eight-certificate.json`: exit 0, 0.7 s, "Checked 100 polynomial rows" (it fails with
IndexError if run without the path argument). The proof file cited discovery scripts
`Screens/SOS/probe-rank-eight.py` and `contract-rank-eight.py` that are not in the repository; the
text now says so. Added both commands and expected outputs.

## 7. Changes made

- 25640c3 [Wave 50.3] Fix reference to unbundled discovery scripts; add prior work and replay commands
- (this commit) [Wave 50.3] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. ARCHIVE-REQUESTS: the numerical discovery scripts `probe-rank-eight.py` and
`contract-rank-eight.py` (original path `Screens/SOS/`) are referenced but not bundled (not needed
for the proof). `formalization/replay/wave50_3.py` needs the certificate path as argument; it could
be listed in §C if that section covers formalization replays. Lean statement matches the
SCOPES.md description. Rank 125 looks reasonable.
