---
id: Wave 20.8
rank: 24
path: results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — Pólya's 1918 toroidal-queens congruence and density Hales–Jewett applied to Ku's §5 conjectures
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Ku arXiv:2606.12880 Thm 3.8/Cor 3.9; Furstenberg–Katznelson / Polymath DHJ)
summary: Pólya's square-sum congruence proves Ku's Conjectures 5.1/5.3 (even with 2k+1 holes), explicit 2k+2-hole torus witnesses refute 5.4, and DHJ (plus an elementary k=3 bound) refutes 5.6; all checked, only exposition and credits added.
---

## 1. Statement reviewed

Ku, "Monochromatic k in a row", arXiv:2606.12880v1 (11 Jun 2026; only version), §5.1, read in full
from the PDF. Conjectures quoted verbatim in the proof file:

- C5.1: for every k ∈ 3ℕ, D(k,ℤ²) < 1 − 2/k.
- C5.3 (restatement): for every k ∈ 3ℕ there is no A ⊆ (ℤ/k)² with |L∩A| = 2 for every axis-parallel or diagonal line L.
- C5.4: for every k ∈ 3ℕ there is no A ⊆ (ℤ/k)² with |A| ≤ 2k+2 and |L∩A| ≥ 2 for every such line.
- C5.6: for every k ≥ 2 and d ∈ ℕ, D(k,[k]^d) = 1 − 2/k.

Here k-lines are p + [0,k−1]·d with d ∈ {−1,0,1}^d∖{0} (Def. 2.2), a configuration misses ≥ 2
points of every k-line, D is the maximum density of saturated configurations (= of all
configurations). Claims: (1) no A with |A| ≤ 2k+1 meeting every torus line ≥ 2 times when 3 | k,
hence C5.3 and C5.1 with D(k,ℤ²) ≤ 1 − 2/k − 1/(2k²−k); (2) C5.4 false (k=6, also 9,…,18; and
trivially at k=3 as printed); D(6,(ℤ/6)²) = 22/36; (3) C5.6 false: D(k,[k]^d) → 0 for k ≥ 3;
C(d,⌊d/2⌋)/3^d ≤ D(3,[3]^d) ≤ (2/3)^d; D(3,[3]^3) = 6/27.

## 2. Proof read

- Torus lines = level sets of x, y, x+y, x−y mod k: OK (checked against Def. 2.2 directly in an independent script).
- Two-hit case: each family has each residue exactly twice; squares mod k well defined; identity (x+y)²+(x−y)² = 2x²+2y² gives 4S₂ ≡ 8S₂, i.e. k | 4S₂; 4S₂/k = 2(k−1)(2k−1)/3 and (k−1)(2k−1) ≡ 1 (mod 3) when 3 | k: OK (I wrote out this step in the file).
- One-excess case (2k+1 holes): exactly one excess level per family (added the counting reason); first moments give c ≡ a+b, d ≡ a−b since 2·Σi = k(k−1) ≡ 0; excess squares cancel since (a+b)²+(a−b)² = 2a²+2b²: OK. ≤ 2k−1 holes impossible by rows: OK.
- Transfer to ℤ²: Ku Thm 3.8 (if D(k,ℤ²) > 1−2/k−1/(2k²−k) then D(k,(ℤ/k)²) = 1−2/k) and the §5.1.1 equivalence. I re-read the proof of Thm 3.8: the block argument is sound (the "horizontal" lines there are the vertical length-k segments in a k×(2k−1) block; a partition into 2k−1 k-lines containing any given one exists: the line, k−1 full rows outside its span, k−1 column segments). Only x with second coordinate ≤ k−1 need the periodicity (1), which is what is proved. OK.
- 6×6 witness: recomputed occupancy vectors (2,2,2,2,2,4), (3,3,2,2,2,2), (2,3,2,2,3,2), (2,2,2,2,3,3): OK; the text witness equals the JSON witness.
- C5.4 at k=3: any two points of (ℤ/3)² are on a common 3-line, so an 8-hole set works; Ku himself states D(3,(ℤ/3)²)=1/9. The file now says this explicitly (the proof already called k=3 "trivial").
- Hypercube: combinatorial lines are k-lines (direction 1_I, start with p_i = 1 on I) — OK; DHJ (Polymath 2012 Thm 1.4, checked in arXiv:0910.3926; Furstenberg–Katznelson 1991) gives density → 0: OK. For k = 2 the conjecture is trivially true (value 0), so the refutation is for k ≥ 3, as stated.
- k=3 bounds: equal middle supports ⇒ endpoints of a 3-line (difference has entries in {0,±2}); middle point has strictly larger support; middle-layer words with no 2's: OK. Stirling gives rate 2/3: OK. Note 2^3/3^3 = 8/27 < 1/3 already refutes C5.6 at (3,3).

## 3. Edge cases and hypotheses

k=3 (C5.4 trivially false; C5.3 proof valid for k=3 too: 4S₂/3 = 20/3). k=2 in C5.6 (true, excluded correctly). The congruence requires only 3 | k. Theorem 3.8 needs k ≥ 2; fine.

## 4. Cited results

| citation | used for | how verified |
|---|---|---|
| Ku arXiv:2606.12880v1 Defs 2.1–2.7, Lemma 3.2, Thm 3.8, Cor 3.9, §5.1 | definitions, transfer torus→grid, conjecture text | opened and read (PDF, full text) |
| Pólya 1918 (in Ahrens, Math. Unterhaltungen II) | method credit | not opened; classical, statement confirmed by secondary sources (web search) |
| Furstenberg–Katznelson 1991; Polymath, Ann. Math. 175 (2012) Thm 1.4 | DHJ | Polymath arXiv:0910.3926 opened, Thm 1.4 read |

## 5. Prior work

Queries: arXiv API lookup of 2606.12880 (one version); web search for the paper title + "conjecture"; "toroidal chessboard exactly two queens on every row column diagonal"; "2n queens torus Pólya sum of squares". No citing work or earlier resolution found; the multiplicity-two toroidal-queens question did not turn up. Classification NO-EARLIER-MATCH (method = Pólya; C5.6 = immediate from DHJ, which the file says). Credits rewritten with exact references.

## 6. Reproducibility

- Bundled `checks/check_ku_density.py`: PASS, < 0.1 s, output matches. Reviewed code: witnesses checked against all four families mod n; cube search enumerates all 3-lines as pairs (x,z) with all-even differences and midpoint, then exhaustive clique search (bitmask, no pruning beyond "remaining ≥ k") — complete.
- Independent (mine, scratch): (a) re-verified all five witnesses by enumerating every toric line p + t·d from Def. 2.2 (added to repo as `checks/verify_witnesses_from_definition.py`, SANITY-ONLY, PASS); (b) z3 pseudo-Boolean: max |S| in [3]^2 is 3, in [3]^3 is 6 (matches 6/27); minimum hole count on the 6×6 torus: 12 unsat, 13 unsat, 14 sat (independent confirmation of 22/36). The same z3 run for 9×9 did not finish within the 30-minute background limit (not needed: the 9×9 lower bound is the theorem, the witness is verified).
- Roles: witnesses THEOREM-CRITICAL for refuting C5.4; cube search THEOREM-CRITICAL only for the exact value 6/27; congruence loop SANITY-ONLY. Added `checks/REPLAY.md`.

## 7. Changes made

- 432ab27 [Wave 20.8] Add self-contained statement and fill in the modular steps
- e38ec8d [Wave 20.8] Credit Pólya, density Hales-Jewett and Ku precisely
- 1e6b1ce [Wave 20.8] Add replay instructions and a definition-level witness check

## 8. Open gaps and coordinator requests

No gaps. Suggested `catalog.tsv` credit_and_scope_notes for Wave 20.8 (optional precision):
"C5.1 and C5.3 are one transferred question (counted once), settled by Pólya's 1918 toroidal-queens congruence via Ku's Thm 3.8; C5.4 is already false at k=3 as printed (refuted nontrivially at k=6,…,18); qualitative C5.6 high-dimensional limit follows from density Hales–Jewett (Furstenberg–Katznelson 1991; Polymath 2012). Retained scope: modular one-excess/two-hit, exact k=6 torus, and quantitative ternary bounds."
