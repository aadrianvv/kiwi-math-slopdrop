---
id: Wave 2.4
rank: 183
path: partials/wave-2-4-directed-p4-seven-templates/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Choi–Lidický–Pfender 2020 Conj. 1 (k=4) open; no bound for iterated substitutions of small templates found
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The induced directed-P4 bound n^4/124 (density 6/31) for all iterated substitutions with oriented templates on at most seven vertices is correct; the exact enumeration and integer chamber certificate replay byte-for-byte, and the file now states the class and the open remainder precisely.
---

## 1. Statement reviewed

Class: oriented graphs built from single vertices by iterated substitution into oriented
templates on ≤ 7 vertices (templates may vary per node); equivalently it contains every oriented
graph whose modular decomposition has prime quotients of order ≤ 7. Theorem: every such graph
on n vertices has ≤ n⁴/124 induced directed P4's, so density ≤ 6/31 + o(1); tight for the
iterated balanced blow-up of the directed C5.

Source: Choi–Lidický–Pfender, Discrete Math. 343(10) (2020) 112015, arXiv 1811.03747 (PDF read):
Conjecture 1 states I(P⃗_k) = k!/((k+1)^{k−1} − 1), = 6/31 for k = 4, over all oriented graphs.
The entry is a partial result toward k = 4, and the file says so ("arbitrary hosts remain open").
I added a precise Statement paragraph (the file had only prose) and the current status of the
conjecture. No Lean badge.

## 2. Correctness

Read in full: the induction over the substitution tree; the reduction to full two-shadow supports
(moving weight between two vertices with no common hyperedge keeps E linear in each and raises
Σx⁴); the supporting six-vertex proof: ≤ 5 vertices via concavity in the product t (identity
a⁴+b⁴ = s⁴ − 4s²t + 2t² rechecked; uniform values 0, 7/8, 26/27, 1/2, 0 recomputed), type A
(merge into vertex 1 or 2; coefficient comparison checked), type B (complement pairs form the
six-cycle 2-4-0-5-1-3; each hyperedge splits 2+2; 1 − u⁴ − v⁴ = 2uv(2 − uv); bound 1/126
recomputed). The module argument (P4 has no module of size 2 or 3) is correct.

Seven-vertex certificate, code read line by line (04b, 04d, 04i):
- 04b: orbit marking over all 720 relabelings with arc reversal when the order of a pair flips;
  21480 representatives = OEIS A001174(6); every 7-vertex orientation is a relabelled extension
  of a representative. P4 test: exactly 3 arcs and a Hamiltonian walk from a source ⇒ exactly
  the directed path.
- 04d: canonical forms and maximality tested against all relabelings of earlier, larger
  maximal masks (transitivity makes this sufficient).
- 04i: x_i = y_i+…+y_7 on the standard chamber with every relabelled mask (all 7! orders covered,
  duplicates removed). The kernel ∏max(0, c_j − j + 1) and the base 24(t₁t₂t₃t₄ − t₁) for
  (Σx)⁴ − Σx⁴ derived independently and agree. Merge certificate: diff = (x_i+x_j)⁴ − x_i⁴ − x_j⁴
  + 124(E_after − E_before), with E_after on the induced 6-vertex sub-template (a realised
  mask, so the six-vertex result applies). AM–GM witnesses: β+γ = 2α checked, c > 0,
  residual ≥ 0, all integer.
- Using maximal masks is valid because F is antitone in the mask for nonnegative weights, and
  the 11 maximal masks are realised masks.

Independent numerical spot check (scratch, scipy Nelder–Mead, 60 starts per mask): min of
1 − Σx⁴ − 124E over the simplex is ≥ −5e−16 for all 11 masks (zero is attained trivially at a
vertex of the simplex). No issue found.

Supporting 04n (one extra type in the 25-block construction): the identity
24·3150/25⁴ + δ/25³ = δ (δ = 6/31) and 24·504/25³ < 4δ ⇔ 504·31 < 25³ rechecked; module argument
excludes the other mixed copies. Correct, conditional as stated.

## 3. Edge cases and hypotheses

Single vertex: count 0. Supports of size ≤ 5 handled analytically. Templates with non-full shadow
reduce by merging. Degenerate modular-decomposition nodes are covered by 2-vertex templates.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Choi–Lidický–Pfender, DM 343(10) 2020, arXiv 1811.03747 | Conjecture 1, C⃗5 construction, flag bounds | arXiv PDF opened and read (§1, §4) |
| Bożyk–Grzesik–Kielak, DM 345(7) 2022, arXiv 2010.11664 | status of P⃗4 (open, ≈0.193552) | arXiv PDF opened, table read |

## 5. Prior work

Queries: arXiv API `au:Grzesik AND au:Kielak`, `ti:"directed paths" AND ti:inducibility`,
`abs:"directed path" AND abs:"iterated blow-up"` (0); `abs:inducibility` searches were swamped by
stemming ("induced") and gave nothing relevant. OpenAlex: all 18 works citing CLP (to Oct 2026),
including Lidický–Volec 2610.33850 (SDP methods; checked: nothing on P⃗4), 2606.00290,
2605.15021, JGT 2026 four-vertex tournaments, Bożyk–Grzesik–Kielak 2022 — none proves 6/31 for
a class of iterated substitutions. Zenodo: `inducibility` (101; only phylogenetic-tree and
biomedical records), `"directed path" AND inducibility`, `"inducibility" AND oriented`,
`"directed P4"`, `"oriented path" AND induced AND density`, `"1811.03747"`, `Choi AND Lidicky AND
Pfender` (all 0), `"6/31"` (unrelated). Web: one search (nothing beyond CLP/BGK; found
2606.06202 on blowup graphs, unrelated). Classification NO-EARLIER-MATCH; the method
(substitution induction + symmetrisation + chamber certificates) is standard and is now credited
as such.

## 6. Reproducibility

In a scratch copy of `checks/` (g++ 13.3, Python 3.13/NumPy):
- `./six` → 705 / 150, types A and B (0.37 s);
- `./seven` → 21480 parents, 3733 masks (0.82 s);
- `./can` → log byte-identical to the bundled log (0.13 s);
- `python3 04i-directed-p4-seven-verify.py` → `Verified chambers: 27720 (nonnegative, merge,
  AM–GM): [26916, 790, 14]` (0.83 s; matches the baseline);
- `./inv` → `max 504 (15 maximizers)` (0.89 s).
What it establishes: (i) the six-vertex full-shadow masks have exactly two maximal types up to
labels; (ii) the seven-vertex full-shadow realised masks have 11 maximal classes; (iii) for each,
F ≥ 0 on every ordered chamber by nonnegative coefficients, a merge to the six-vertex case, or an
integer AM–GM certificate. Together with the hand proofs this is the theorem. THEOREM-CRITICAL.
Added a Reproducibility section with commands and expected outputs.

## 7. Changes made

- 43fce3a [Wave 2.4] Add statement, prior-work section and replay record

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Choi–Lidický–Pfender Conjecture 1 (k=4) proved inside the class of iterated substitutions with oriented templates on at most seven vertices (all prime modular quotients of order at most 7); lower construction and T3-free case are Choi–Lidický–Pfender; the unrestricted conjecture remains open."
- `RANKING.md` blurb: "Directed P4 density at most 6/31 for every iterated substitution with templates of order at most seven, by an exact integer chamber certificate; the unrestricted Choi–Lidický–Pfender conjecture remains open."
- Rank 183 looks about right.
