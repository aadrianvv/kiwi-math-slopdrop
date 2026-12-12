---
id: Wave 49.6
rank: 182
path: self-posed/wave-49-6-toroidal-ribbon-height-parity/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — planar case Pak 2000 / Moore–Pak 2002; the poser's shifted (cylindric) torus is treated in Alexandersson–Kantarci Oğuz 2023 §5, not the plain torus
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: On the plain m×n torus the antisymmetrized north-step profile of any k-ribbon tiling (k odd) is gcd(k,m,n)-periodic, so the total height is even when gcd(k,m,n)=1, both parities occur when k divides m and n, and for odd prime powers with m,n ≥ k both occur iff p divides m and n; the twisted signed-area argument is correct; the cylindric results of Alexandersson–Kantarci Oğuz (2023), the setting the source's author intended, are now credited.
---

## 1. Statement reviewed

Plain m×n torus (m,n ≥ 2), k > 1 odd, k-ribbons = paths of k distinct cells with east/north steps; V_j = number of tiles with a north step at position j (1 ≤ j ≤ k−1), B_j = V_j − V_{k−j}, B_0 = 0, d = gcd(k,m,n). Theorem: B is d-periodic on Z/k; hence d = 1 ⇒ total height even; k | m,n ⇒ both parities occur; for k = p prime: odd total occurs iff p | m,n; for k = p^a, m,n ≥ k, k | mn: both parities iff p | m,n. Source: MO 350931 (Per Alexandersson, 22 Jan 2020; opened via API: one answer by Paseman, score −1, partial; 24 comments). The question proves nothing about tori itself; its last paragraph asks, for a torus and odd k, whether the number of ribbons occupying an even number of rows is even. Ville Salo's comment gives a 3×3 plain-torus counterexample; the author then says his torus carries a shift. The entry is a self-posed variant on the plain torus; it was stated as "the toroidal assertion as posed is false", which is true only for the plain gluing — the text now records the author's shifted setting and where it is treated.

## 2. Correctness

Read in full: the lifted tiling and boundary graph K (connected; tile boundaries generate the cycle space); Moore–Pak edge increments and the cell boundary sum 2ζ^{x+y−1}(1−ζ) (recomputed), vanishing for a k-ribbon; deck shifts multiply increments by ζ^m, ζ^n, giving commuting affine maps with a common fixed point unless ord ζ divides d (recomputed: ord ζ | m and n iff ord ζ | gcd(k,m,n)); deck-invariance of Im(F̄(u)F(v)) in centred coordinates and cancellation over edge orbits, so the developed signed areas sum to 0; Fourier step (B̂(a) = 2i Σ V_j sin(2πaj/k); support in multiples of k/d ⇒ d-periodic; d = 1 ⇒ V_j = V_{k−j} ⇒ even total). Moore–Pak Proposition 3.3 opened: A = 2 Σ a_k sin(2πka/n) for ±1 labels; the indicator form differs by a constant factor because Σ_j sin(2πaj/k) = 0. Numerical check (scratch): developed boundary area / Σ e_j sin(2πaj/k) = −4 for every step word and every a, k = 3, 5, 7. Constructions: diagonal k×k tiling (each prefix translate covers one diagonal once; total north = k); seam insertion (read for coherence, tested by the script); prime-power construction (recomputed: reduction to odd m′, n′ keeps gcd and k | m′n′; level sets of s = x+y mod d; ribbon = word repeated r times minus last step; parity r(d−u) − 1_N odd; number of ribbons m′n′/k odd; order condition; for u = d−1 the p-part argument from min(v_p m′, v_p n′, a) = b); even construction via k = a₀b₀ (b₀ − 1 even). No error found.

## 3. Edge cases and hypotheses

The periodicity theorem does not need m,n ≥ k; that hypothesis is used only to identify height with rows met minus one and in the prime-power classification (m ≥ k makes m − k ≥ 1 for even m). k = 3, 3×3 torus: d = 3, both parities, consistent with Salo's example. For composite non-prime-power k only a sufficient condition is claimed, as stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 350931 | question, comments | opened (API) |
| Moore–Pak, JCTA 98 (2002) 1–16 | Prop. 3.3 (signed-area formula) | PDF opened, Props. 3.3–3.4 read; metadata via Crossref |
| Pak, TAMS 352 (2000) (added) | planar parity (credit) | bibliographic, via Stanley's MO comment; not opened |
| Alexandersson–Kantarci Oğuz, arXiv:2311.07382 (added) | prior work on the shifted/cylindric setting | PDF opened, §2.3, §5 (Def. 19–Cor. 24, Example 18) read |
| Trotter–Erdős, JGT 2 (1978) 137–142 | related construction | Crossref metadata |
| Left to Solve PR (github.com/lefttosolve2/…/pull/25707) | planar k = 3 Lean proof (background) | not checked: github.com is not reachable from this environment |

## 5. Prior work

Queries. arXiv API: `au:Alexandersson` (30 most recent; relevant: 2311.07382 Cylindric Schur functions, 2605.03473 Polynomials from tilings of rectangles — the latter about Ferrers-shaped tiles, not height parity), `abs:ribbon AND abs:torus AND abs:tiling`, `abs:"ribbon tiles" AND abs:invariant`, `abs:ribbon AND abs:tilings AND abs:cylindric`, `abs:"border strip" AND abs:torus`, `abs:"signed area" AND abs:ribbon` (0 each). Zenodo API (all authors): `350931`, `tromino AND torus AND parity`, `"ribbon tiling" AND toroidal`, `Alexandersson AND tromino` (0); `ribbon AND torus AND tiling`, `"signed area" AND ribbon` (one unrelated hit each). Local He records (grep `ribbon|350931|signed area|Moore.Pak|border.strip|cylindric|…`): many ribbon-Schur and LLT titles, none on tiling height parity of tori. Suggested record 24767673 ("Phase Stabilization and Toroidal Separation on a Given Sequence", He, created 3 Dec 2026, 02:47 UTC): read the metadata — it is about Ramsey stabilization of phase labels for separated sequences in complex Banach spaces (MO 507151); unrelated, no PDF comparison needed.

Closest work: Alexandersson–Kantarci Oğuz (Nov 2023) study ribbon tilings of cylindric diagrams — the shifted torus the source's author described — and prove tiling-independence of the height parity for good pairs / inner-strict diagrams (Thm 23, Cor 24) with examples where it fails (Ex. 18), by a boundary-word pairing count. They do not treat the plain torus or a gcd criterion. Classification NO-EARLIER-MATCH for the plain-torus theorem, with the planar ingredients credited to Pak and Moore–Pak.

## 6. Reproducibility

`python3 checks/check-toroidal-ribbon-parity.py` → exit 0, 14.1 s (baseline 16.9 s), output as baseline. Code read: exact cell-level checks of the constructions (partition, ribbon length, parity) and an exhaustive parity-set enumeration for k ∈ {3,5}, area ≤ 42 (expects both parities iff k | W and H). SANITY-ONLY. Replay paragraph added.

## 7. Changes made

- 2e56374 [Wave 49.6] Credit Alexandersson–Kantarci Oğuz's cylindric parity results; add Prior work and replay

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Plain-torus variant of MO 350931 (self-posed). Planar parity: Pak 2000, Moore–Pak 2002; 3x3 plain-torus counterexample: V. Salo (MO comment). The poser's shifted (cylindric) torus: height-parity results in Alexandersson–Kantarci Oğuz, arXiv:2311.07382 (2023), §5."
- The Left to Solve PR link could not be checked (github.com unreachable).
- Rank 182 is reasonable for a self-posed variant.
