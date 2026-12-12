---
id: Wave 36.6
rank: 87
path: results/algebra-and-coding/wave-36-6-finite-heisenberg-spherical-growth/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Blachère 2003 (Colloq. Math. 95, Thm 2.2) exact word metric on H3(Z) is the d=1 interval lemma; CayleyPy Growth (arXiv:2509.19162) only conjectures; Vidar–Manalang 2017 not accessible
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The finite-sum sphere-size formulas for H_{2d+1}(Z/m) (symmetric and positive generators) and the first-departure degree min(ceil(m/2), ceil(2 sqrt m)) are correct; the d=1 interval lemma is Blachère's Theorem 2.2 in another form and is now credited, a statement section and a first-departure sanity check were added.
---

## 1. Statement reviewed

For m ≥ 2, d ≥ 1, H = H_{2d+1}(Z/m) with law (x,y,z)(u,v,w) = (x+u, y+v, z+w+x·v). (A) With
symmetric coordinate generators, the ball size B_r is Σ over horizontal residues (u,v) of the
size mod m of the union of at most two central integer intervals, one per parity class
(S−S₀)/m mod 2 over horizontal lifts (x,y) of ℓ¹-norm ≤ r, each of width W = P + 2E with E the
best single-pair gain of K = ⌊(r−‖x‖₁−‖y‖₁)/2⌋ extra steps; spheres vanish beyond
2d⌊m/2⌋ + 2⌈2√m⌉. (B) With positive generators the fiber size is min(m, 1+T). (C) The symmetric
polynomial agrees with the growth series of H_{2d+1}(Z) below degree r₀ = min(⌈m/2⌉, ⌈2√m⌉) and
differs at r₀. Source MO 466094 (Evseev 2024, fetched via API: no answers; comments read) asks
"Do we know the general form of these polynomials? Are the generalizations for the
higher-dimensional Heisenberg groups known?" and about root patterns. The entry answers the
first two by an explicit finite enumeration (not a closed form) and says it makes no root claim;
the header/scope line is accurate. I added a **Statement** paragraph making (A)–(C) explicit.

## 2. Correctness

Read in full: the one-pair interval lemma (range bound u+v ≤ x+a from the two visiting orders;
center ≤ (y+b)v + bu ≤ (x+a)(y+b); extremal ordering; reversal z ↦ xy − z; adjacent swaps change z by
0 or ±1); nestedness in K; the multi-pair reduction (convexity of k ↦ F(a,b,k) − ab — I re-derived
the gains a,…,a, then a, a+1, a+1, a+2, … from ⌊n²/4⌋ differences, so F(k) − ab ≤ (k/K)(F(K) − ab) and
the sum over an allocation is at most the best single pair); parity S ≡ W mod 2 so endpoints are
integers; the mod-m class argument (same class ⇒ centres differ by a multiple of m, so intervals
are concentric mod m). Radius bounds: shortest horizontal lift ≤ 2d⌊m/2⌋; a rectangle loop of
length 2⌈2√m⌉ reaches every central shift in [−ab, ab] ⊇ [0, m]; directed analogue 2d(m−1)+2m. (C):
ball injectivity ⇔ no kernel element of length ≤ 2r (split argument), and injectivity on the
(r−1)-ball preserves lengths, so spheres agree below the first failure and differ at it;
horizontal kernel elements have length ≥ m (attained), central ones need ⌊K²/4⌋ ≥ m ⇔ K ≥ ⌈2√m⌉
(checked the odd-K case: K² ≡ 1 mod 4). No issue found. Typo fixed: a literal "\r" in the
first-departure paragraph.

## 3. Edge cases and hypotheses

m = 2: x = x⁻¹, handled by the formula (BFS agreement); r₀ = 1. Small m: r₀ = ⌈m/2⌉ for m ≤ 14,
consistent with the asker's comment that ⌈2√n⌉ is the rule for n > 14 (m = 15, 16 tie). d ≥ 2:
F(0,0,K) = ⌊K²/4⌋ in every rank (splitting K among pairs cannot help).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 466094 (Evseev 2024) | source question, onset comment | opened (SE API: body + comments) |
| Blachère, Colloq. Math. 95 (2003), Thm 2.2 | d=1 word metric; d(0,0,z) = 2⌈2√z⌉ | opened PDF (impan link), Thm 2.2 read |
| Duchin–Shapiro arXiv:1411.4201 | rationality, context only | abstract only |
| CayleyPy Growth arXiv:2509.19162 | related conjectures (added) | opened PDF, §§3.9–3.10 read |
| Vidar–Manalang, DLSU Research Congress 2017, CENSER-III-041 | possibly related (added) | could not access (HTTP 403); title/abstract snippet from search only |
| Left to Solve page mo-466094 | m=2, d=1 formalization | opened: formal statement is the m=2 example only |

## 5. Prior work

Queries: web "growth polynomial finite Heisenberg group Z/n Cayley graph sphere sizes diameter";
web "exact word length formula higher-dimensional discrete Heisenberg group"; web "Vidar Manalang
wordlength finite Heisenberg group"; arXiv API all:CayleyPy, "finite Heisenberg" AND growth,
Heisenberg AND "growth polynomial" (no hits for the last two); MSE 4868762 (no answers); MO search
"finite Heisenberg group diameter Cayley" (MO 462057, distance distribution, related); OEIS for the
d=1 diameter sequence 4,4,6,6,8,8,8,8,10,… (no match) and "Heisenberg growth polynomial" /
"Heisenberg diameter" (nothing relevant). Closest: Blachère's exact metric on H₃(Z) (the d=1
infinite-group ingredient — previously described as merely "related", now credited as equivalent
to the one-pair lemma), CayleyPy Growth (numerical conjectures on diameters/normality, no formula),
Vidar–Manalang 2017 on word length in H₃(Z/p) (unread; the main residual risk to the novelty
claim, hence confidence medium). Classification `NO-EARLIER-MATCH` for the finite-group formula in
all m, d and for (C).

## 6. Reproducibility

Proof is computation-free; the check is SANITY-ONLY. `python3
checks/finite_heisenberg_growth.py` from the entry directory: exit 0, 0.6 s, 23 lines "… matches BFS
in both generator conventions" (baseline: exit 0, 1.4 s). It reads correctly: the formula is
compared with BFS at every radius for d=1 (m≤17), d=2 (m≤6), d=3 (m≤3); the directed branch
enumerates all lifts rather than the T-maximum, which is equivalent. It did not test (C), so I
added `checks/first_departure_check.py` (BFS of finite and integral groups; d=1, m≤40 and d=2, m≤8;
prints `ok`, 1.2 s). Added a Reproducibility section.

## 7. Changes made

- 0ca6b31 [Wave 36.6] Credit Blachère's H3 word metric, add statement, prior work and replay section
- (this commit) [Wave 36.6] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column replacement: "Prior open-math-agents Lean proof
handles mod 2 finite polynomial; retained scope is the all-modulus/rank theorem. The d=1
central-interval lemma is Blachère's H3(Z) word metric (2003, Thm 2.2), credited." Archive request:
the Vidar–Manalang 2017 DLSU proceedings paper (CENSER-III-041) could not be opened from this
environment; a reader with access should confirm it does not contain finite-group sphere counts.
Rank 87 looks reasonable.
