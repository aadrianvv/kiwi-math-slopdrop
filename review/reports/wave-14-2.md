---
id: Wave 14.2
rank: 52
path: results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends Tevet (Comb. Number Theory 14 (2025) 239–249) Thms 1–2 from badly approximable to all irrational angles and answers his two "Further Questions"
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two-way linearization to the covolume-π lattices L_α(r), the lattice-or-line dichotomy (excluding Z×R, contrary to Tevet's conjectured list) and the block continued-fraction realization of every covolume-π lattice are correct; edits were the journal name, verbatim source questions, credit and replay sections.
---

## 1. Statement reviewed

X_α = {√n e^{2πiαn}}, L_α(r) = {(q/(2r), 2πr(αq − p))}. For irrational α the nonempty escaping
(Chabauty) limits are exactly translates and rotations of accumulation points of L_α(r), r → ∞;
each is a covolume-π lattice or a line. BA α: only lattices, no empty limit. Non-BA α: ∅, every
affine line and at least one covolume-π lattice occur. Never a point, discrete line, Z×R or the
plane. Rational α: ∅ and lines parallel to the rays. Every covolume-π lattice occurs for some
(lattice-dependent) BA α.

Source (fetched: arXiv 2506.22863 v1 and v2 PDFs, HTML, MSP landing page): closing section
"Further Questions" (unnumbered, after §4) asks (a) whether every covolume-π lattice is a Chabauty
limit for some BA angle, and (b) what the limits are for non-BA irrational α, with the conjectured
list ∅, R, Z², Z×R and the question whether lattices have covolume π. The entry answers (a)
positively and (b) completely, showing Z×R never occurs. Header "§4" is acceptable (the HTML
places the section at the end of S4); statement now says where. The journal is *Combinatorics and
Number Theory* (MSP; formerly Moscow J. Combin. Number Theory), 14(3–4) (2025) 239–249; v1 and v2
have identical Further Questions.

## 2. Correctness

Read in full: the window estimates (|q| = O_R(r), δ = O_R(1/r); principal p unique for large r),
the Taylor expansion (each error term q²/r³, rδ², qδ/r is O_R(1/r) — re-derived), the two-way
Fell matching, the reduction of an arbitrary escaping limit to a centred rotated lattice limit,
the rotation-density/closure argument for all rotations; the fixed-covolume dichotomy (shortest
vector → 0 forces perpendicular spacing π/|u| → ∞, so only the line survives — this is what
excludes Z×R); the convergent basis at r = q_j (bounded since |q_jα−p_j| ≤ 1/q_{j+1}); BA lower
bound; non-BA line via r² = q/(4π|αq − p|) and the empty limit by perpendicular translation;
rational case (coherence). Realization: basis normalization (v·w < 0, |w_y| > |v_y| > 0, small
rotation to 0 < w_x < v_x); β, A fractional-linear in tan θ with derivative ∝ det ≠ 0
(re-derived); the formula v = (t, επ/(t(A+β))), w = (βt, −Aεπ/(t(A+β))) from |det| = π
(re-derived); q_i/q_{i−1} = [c_i; …, c_1] and A_i = [c_{i+1}; …] agree with β, A in j digits;
e_{i−1}/e_i = −A_i and |q_ie_i| = 1/(A_i + β_i) (re-derived from α_i q_{i−1} + q_{i−2} =
(α_{i+1}q_i + q_{i−1})/α_{i+1}); sign e_i = (−1)^i fixed by the parity digit; the limits of the two
convergent vectors at r_i = q_i/(2t) equal v, w. All OK.

## 3. Edge cases and hypotheses

r real vs √n handled by rounding (relating maps → identity). Limits are taken in compact Fell
space, so subsequences exist. McMullen hypotheses: the local reparametrizations are monotone
bi-Lipschitz on a closed subinterval and extended linearly, hence quasisymmetric homeomorphisms
of R; absolute winning sets are dense, so the intersection meets the interval. The realizing α
depends on the lattice (one BA α cannot realize lattices arbitrarily close to the cusp) — stated.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Tevet, arXiv:2506.22863 (v1, v2), Comb. Number Theory 14 (2025) 239–249 | source questions; Thms 1–2 credited | opened and read (abstract, §1, §3, Thm 2, Further Questions); journal metadata from MSP page and arXiv journal_ref |
| Akiyama, Nonlinearity 33 (2020) 2533–2540, arXiv:1904.10815 | Delone iff BA (no empty limit for BA α) | abstract read ("Delone set if and only if its angle is badly approximable"); bibliographic data from Tevet's reference list |
| McMullen, GAFA 20 (2010) 726–740 | BA absolute winning (Thm 1.3); intersections and quasisymmetric invariance (§1 items 2–3) | opened (author's PDF), §1 read; journal data from zbMATH |

## 5. Prior work

Queries: arXiv API `abs:spiral AND abs:Chabauty` (only Tevet), `abs:spiral AND abs:Delone`
(Akiyama 1904.10815, 2010.06428, 2012.07282), `abs:spiral AND abs:lattice AND abs:Voronoi`
(Yamagishi–Sushida–Sadoc 2006.14723; 2612.03388 *Grain boundaries in parabolic spiral lattices*,
Dec 2026 — abstract read: Voronoi/nearest-neighbour grain boundaries, not Chabauty limits),
`abs:sunflower AND abs:lattice`, `abs:spiral AND abs:"dense forest"` (Tevet; Adiceam–Tsokanos
2111.01843), `abs:Fermat AND abs:spiral` (40 titles scanned); web search "Chabauty limits Fermat
spirals not badly approximable lattice co-volume π every lattice achieved". Marklof 2003.08319
abstract read (√n e^{2πiα√n}, a different set). Nothing addresses Tevet's questions. The local
lattice picture (L_α(r) ↔ diagonal orbit of the lattice of α, bounded iff BA) is the classical
Dani-correspondence viewpoint and is not claimed as new. NEW-EXTENSION: the BA classification
is Tevet's Thm 2 in another form; new are the all-irrational classification (with the Z×R
exclusion and covolume-π statement) and the universal realization.

## 6. Reproducibility

`python3 results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/checks/replay_fermat_spiral_limits.py`
→ `50 centered linearization checks, 10 prescribed endpoint pairs, 4 cusp bounds passed`, exit 0,
0.04 s (baseline 0.2 s). SANITY-ONLY. Read the code: 45 of the 50 linearization checks are
asserted (the `n > 10000` guard skips five); endpoint convergence to (√2−1, φ) and the parity /
|q e| identity are asserted at 280 digits. Added a Reproducibility section saying this.

## 7. Changes made

- 99f2bd4 [Wave 14.2] Quote Tevet's open questions, fix journal name, add prior-work and replay sections
- (this commit) [Wave 14.2] Add review report

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Credits Tevet (Combinatorics and Number
Theory 14 (2025) 239–249; arXiv:2506.22863v2) Thms. 1–2 for the closed-subgroup structure and the
badly-approximable lattice family, and Akiyama (2020) for the Delone property; retained scope
answers Tevet's two Further Questions: classification for every irrational angle (covolume-π
lattices or lines, so no Z × R), and realization of every covolume-π lattice by some badly
approximable angle." Rank 52 looks reasonable (two explicitly posed questions answered, one
conjecture corrected).
