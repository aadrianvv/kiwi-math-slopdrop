---
id: P1b
rank: 36
path: projects/colorful-convex-partitions/README.md#theorem-register
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — beyond BRSZ 2019 Thm 4 (d colors), Kano–Kynčl Thm 4 (k=d, ≤d+1 colors) and P1a (primes)
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: P1a (02-prime-groups.md: cloning lemma, prime counts); external: HKV Lemmas 4, 8; BRSZ Thm 4; Kano–Kynčl Thm 4; KHA §2; BLZ Thm 6.1; Ghrist Thm 3.1
summary: The register row on three-dimensional count coverage is delivered exactly by U1, U2 (four-block part), U4–U7 (U3 duplicates Kano–Kynčl); the topological inputs, slack/cap arithmetic and the factor-switch enumeration check, and only credit and documentation were added.
---

# P1b — Composite group counts in three dimensions

Earlier partial read: [`review/notes/p1b-partial.md`](../notes/p1b-partial.md) (register restated; pooling definitions in 10/11/13; no composite note uses the 03 power-diagram upgrade). Those points were not redone.

## 1. Statement reviewed

HKV Conjecture 3 (arXiv:1602.02264, p. 2) in $`\mathbb R^3`$: points in general position (every ≤4 affinely independent), $`kn`$ points, $`k\ge3`$, color stocks with $`\sum_i\min(c_i,n)\ge3n`$ (HKV Lemma 4) ⇒ a partition into $`n`$ sets of size $`k`$, each with ≥3 colors, with pairwise disjoint hulls. The register row claims this for $`n\in\{1,\dots,7,10,\dots,15,30\}`$, every prime and every twice-prime, at all $`k\ge3`$; and at $`k=3`$ (rainbow triangles, the Kano–Suzuki setting) additionally for $`n=8,9`$. Explicitly not claimed: $`n=8,9`$ at $`k\ge4`$, and composite counts in general. No Lean.

Coverage the chain delivers (checked to match the row exactly, nothing more):

| n | k=3 | k≥4 |
|---|---|---|
| prime | P1a | P1a |
| 4 | Kano–Kynčl Thm 4 (U3 alternative) | U1 (k=4), U2 |
| 2p, p≥3 | U6 (five-class palettes; else Kano–Kynčl) | U4 |
| 8 | U7 | not claimed (`ordinary(8)` fails at (5,5,6)) |
| 9 | U6 replay, first prime 3 | not claimed (`ordinary(9)` fails at (4,7,7)) |
| 12 | U6 replay, p=3 → 4 groups | U6 replay, p=3 or 2 → 4 or 6 groups |
| 15 | U6 replay, p=3 → 5 groups | U5 (p=5,q=3, else p=3,q=5) |
| 30 | U6 replay, p=3 or 5 → 10 or 6 | U6 replay, p=2,3,5 → 15, 10, 6 |

## 2. Correctness

Basis `targeted read`. Per note: what it proves / assumes / what I checked in full.

- **U1** (n=4, k=4). Assumes HKV Lemmas 4, 8 (Lemma 8 needs k≥d+1, m≥2d−1: holds) and BRSZ Thm 4. Read in full: reduction to (8,3,3,2), (7,3,3,3); limiting ham-sandwich plane with ≤3 boundary points and common per-ball fractions; independence of rounding on disjoint color groups; the "mixed three-point pool" argument (otherwise all three B on the plane plus a C: four coplanar points); the (7,3,3,3) measure total+C−D, the bounds C,D ≤2.25 per side, the extension of the forced minor points to four with caps 2 (partition-matroid augmentation); both halves' capped sums 6. Two-block base via bundling into ≥3 supercolors (checked the parity count). The "unbounded family" and the (16,6,5,5) remark are not used.
- **U2**, four-block section (n=4, all k≥4): with one heavy class the minorities are (3,3,2) or (3,3,3); same cut with A rounded to 2k−4/2k−5 ≥2. Read in full. Eight-block section belongs to the register row "Saturated eight-group geometry", not P1b; not refereed (its check was run, §6).
- **U3** (n=4, k=3). Every terminal palette at n=4 has ≤4 classes (recomputed: (4,4,4), (4,3,3,2), (3,3,3,3)), so this is Kano–Kynčl Thm 4; the note says so. Rainbow cap lemma read for coherence only (Borsuk–Ulam to $`\mathbb R^2`$ via a Tietze extension of $`K_4`$ embedded in the plane; coplanarity contradiction).
- **U4** (n=2p, k≥4). Read in full. Topological input: the Euler-class argument of 02 with one heavy balancing vector ($`e^1`$) and the marker complex with row cap 1, column caps $`\lambda_X<p`$, $`\sum\lambda_X\le2(p-1)`$, which is exactly the a=1 case of 02's cloning lemma ($`\sum b_i\le(a+1)(p-1)`$); $`e^2`$ has degree $`2(p-1)=(d-1)(p-1)`$ and is nonzero on $`F(\mathbb R^3,p)/C_p`$ by BLZ Thm 6.1 (also for p=2). Marker max(0, x−max(q,m−q,h)): continuous, ≤1 positive per cell, ≥1 column-cap bound $`rh<|X|`$. Limit masses: A = |A|/p ≥ q, minorities total T, each ≤ h (needs h ≥ q: h ≥ H = T−q ≥ q). Deficit per cell ≤ h−H, total p(h−H) < 1, flow with witness cap q per color and lanes 3q, q(k−3): checked. q=1 arithmetic and all four q=2 cases (j=0,1,2,≥3) rechecked by hand, including f_max ≥ (2p−1)/3 > p/2 for p>2 and the j=2 contradiction 4p−2 < 4p+2. Independent exact check of the U4 rule and of U5's selective criterion on all 563,908 twice-prime triples for odd p<80: no failure (scratch script, not bundled).
- **U5** (n=15, k≥4). Read in full: per-color thresholds keep ≤1 marker per cell; shortfall only from a color with x_i>H, which is then unique, at most $`a_i`$ such cells, each costing ≤ h_i−H; $`\sum a_i<S/H\le2p`$; the identity $`\sum\rho_i=q-(p-1)(S-2pq)/p`$; the repair h_i=c_i/a_i costs ρ_i; saturated baseline formula and its failure set (all r_i>0, Σr_i=q); the 5×3 / 3×5 switch argument (two quotients equal to 2 force residues 3+3>5). The bundled script with `ordinary(15,[5,3])` agrees ({5: 99, 3: 3}).
- **U6** (rainbow twice-prime; factor switches). Read in full. At k=3 merging gives ≤5 classes; ≤4 is Kano–Kynčl. Five classes at n=2p: masses scaled by 1/2, threshold 1, no heavy color (r=3, a=2), caps ceil(c/2)−1 ≤ p−1 with sum 3p−5+o/2 ≤ 3(p−1) (o even ≤4); zero markers force zero shortage; flow with witness cap 2. Checked exhaustively for p<80 (173,708 palettes, no failure). Factor-switch test $`\sum_i r_i\ge3q`$ and the k≥4 test match the script line by line; all subcounts (3, 4, 5, 6, 10, 15) are earlier links. I added one expository sentence saying this is 02's r=3 case with constant thresholds.
- **U7** (n=8, k=3). Read in full: version 1 of the cap theorem (|X|≥6t, colors ≤2t): cap of mass T well defined and continuous; at most two positive excesses by the quota sum; antipodal caps disjoint ⇒ excess supports disjoint ⇒ equivariant map $`S^2\to F(L,2)`$; nonexistence via torsion-free braid group (the image of the generator of $`\pi_1(\mathbb{RP}^2)`$ is an element of order ≤2 that lifts to a non-closed path, hence nontrivial: contradiction). Limit case: integral boundary selection exists (partition matroid with total), sign perturbation gives a strict plane. Application: the unique five-class palette (5,5,5,5,4) (recomputed), t=3, sides 9 and 15 with color caps 3 and 5, primes. Version 2 and the "n=q+r" remark read for coherence only (not used).

No error found; no repair needed.

## 3. Edge cases and hypotheses

- k=3 vs k≥4: HKV Lemma 8 reduces to ≤4 colors only for k≥4 (m=2d−2); at k=3 to ≤5 (2d−1). The chain respects this (U4/U5 and U6's ordinary test for k≥4; U6/U7 for five-class rainbow palettes).
- Single heavy class with exactly three minorities is the only non-BRSZ case at k≥4 (two minorities would need sum ≥2n with each <n); checked.
- p=2 in supercells (n=12 via 2×6, n=30 via 2×15): $`e=t`$, $`e^2\neq0`$ in degree 2 < 3; fine. U4 with p=2, q=2 is replaced by U2 (j=1 rule needs p>2).
- Count 6 at k=3 and count 4 at k=3: no five-class palette; Kano–Kynčl.
- Only ordinary affine general position is used; no single-power-diagram claim (confirmed in the partial note).

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| HKV, arXiv:1602.02264, Conj. 3, Lemma 4, Lemma 8, §2 merging, Thm 7 | problem, count criterion, reduction to 2d−2 / 2d−1 colors | opened; statements read (pp. 2–6) |
| BRSZ, arXiv:1705.03953, Thm 4 | d-color case after merging; two-group base | opened; statement read |
| Kano–Kynčl, arXiv:1503.06856, Thm 4 (Kano–Suzuki Conj. 3) | rainbow palettes with ≤4 classes | opened; statement read |
| KHA, arXiv:1306.2741, §2 | continuous equal-mass power diagrams | abstract; statement checked in P1a |
| BLZ, arXiv:1207.2852, Thm 6.1 | nonvanishing of $`e^{d-1}`$ | abstract; statement checked in P1a |
| Ghrist, arXiv:math/9905023, Thm 3.1, Cor. 3.2 | graph configuration spaces aspherical, braid groups torsion-free | opened; statements located (citation pinned in U7) |
| Abrams, PhD thesis (Berkeley 2000) | discretized model (alternative argument) | not opened; not needed given Ghrist |
| 02-prime-groups.md (P1a) | cloning lemma, prime counts | reviewed in P1a; hypotheses matched here |

## 5. Prior work

Queries: web "Kano–Suzuki conjecture disjoint rainbow simplices colored point sets proof"; web "near equipartitions of colored point sets conjecture composite number of parts three dimensions"; web (extended) "partition colored points R^3 disjoint convex hulls each part at least three colors … new cases 2024 2025 2026"; web "Diverse Partitions of Colored Points" (van Kreveld–Speckmann–Urhausen, WADS 2021: algorithmic diversity, unrelated); arXiv API `abs:"Kano-Suzuki"`, `abs:"disjoint rainbow"`, `abs:"colorful islands"`, `abs:"colored point sets" AND abs:"disjoint convex"`, `abs:"rainbow simplices"`, `abs:equipartition AND abs:colored AND abs:"convex hulls"`, `abs:"d-colorful"`; Semantic Scholar citations of 1602.02264, 1503.06856, 1705.03953 (latest: 2610.27956, planar necklaces; none proves new cases of Conj. 3 or of Kano–Suzuki).

Known before: d=2 (HKV); m=d for all n (BRSZ Thm 4), hence every palette with ≥2 heavy colors after merging; k=d, m≤d+1 (Kano–Kynčl), hence every rainbow palette with ≤4 terminal classes, in particular all of n=4, 6 at k=3; HKV Thm 2 (k=4, m=3, inside BRSZ); HKV's remark on powers of two only for m=d. Classification **NEW-EXTENSION**. New registered cases: at k≥4, single-heavy four-color palettes for n=4, 2p (p≥3), 12, 15, 30; at k=3, five-class terminal palettes for n=8, 9, 2p (p≥5), 12, 15, 30 (open cases of the Kano–Suzuki conjecture in $`\mathbb R^3`$). U3 adds only an alternative proof of a known case. Credit sections added to U1–U7.

## 6. Reproducibility

The proof relies on one computation: `checks/colorful-factor-switch-3d-counts-2026-12-05.py` (THEOREM-CRITICAL for counts 9, 12, 15, 30 at k=3 and 12, 30 at k≥4). Code read: exhaustive enumeration (five-class terminal palettes via partitions with the two smallest summing to >n; all light triples with S≥2n), exact integers/Fractions, predicates identical to U5/U6, asserts rather than hard-coded outputs. Run from the project folder: `python3 checks/colorful-factor-switch-3d-counts-2026-12-05.py` → PASS, output as now recorded in U6, <0.1 s. Extra calls: `ordinary(15,[5,3])` → {5: 99, 3: 3}; n=6,10,14,22,26 all pass with p=n/2; `ordinary(8,[2])` and `ordinary(9,[3])` fail, consistent with the register's exclusions.
Cited by U2 but outside P1b: `python3 checks/check-fixed-halving-certificates.py` → `Fifteen exact weighted-bisection directions verified.` (1.2 s). The `.log` it reads is input data, not a script.
My scratch checks (twice-prime U4/U5 rules, rainbow 2p caps, terminal palettes at n=4, 8, 9) are sanity only and not bundled.

## 7. Changes made

- 9317dc4 [P1b] Credit prior work in the three-dimensional count chain U1-U7
- 7af48f0 [P1b] Pin the graph braid citation in U7 to Ghrist Thm 3.1 / Cor 3.2
- 878bb7f [P1b] Document the factor-switch replay in U6

No mathematical repairs. `review/notes/p1b-partial.md` left in place.

## 8. Open gaps and coordinator requests

No open gaps. Requests (shared files):

1. `projects/colorful-convex-partitions/README.md`, sentence under the register: replace "alongside [four rainbow groups](../../projects/colorful-convex-partitions/U3-four-rainbow-groups.md);" by "alongside four rainbow groups ([Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856); alternative proof in [U3](../../projects/colorful-convex-partitions/U3-four-rainbow-groups.md));".
2. Same README, register row "Three-dimensional count coverage": append "Palettes with two heavy colors (BRSZ Theorem 4) and rainbow palettes merging to four colors (Kano–Kynčl Theorem 4) are prior; new are the single-heavy palettes at k≥4 and the five-class rainbow palettes."
3. `RANKING.md` row 36 blurb: replace "including twice-primes and several composites." by "including twice-primes and several composites; new beyond BRSZ 2019 Thm 4 and Kano–Kynčl Thm 4 for single-heavy palettes (k≥4) and five-color rainbow palettes (k=3)."
4. `AUDIT.md` table row for `colorful-factor-switch-3d-counts-2026-12-05.py`: prepend "THEOREM-CRITICAL (counts 9, 12, 15, 30 at size three; 12, 30 at all sizes): ".
5. Rank 36: no change requested; the result is a finite list of new composite cases resting on P1a's method, which is consistent with sitting well below P1a.
6. Cross-entry: the eight-block half of U2 belongs to the "Saturated eight-group geometry" row and still needs its own referee if that row is ranked.
