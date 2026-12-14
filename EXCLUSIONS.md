# Exclusions & Omissions Ledger

To keep **`kiwi-math-slopdrop`** high-signal and honest, large portions of the raw 60-wave local archive were **intentionally omitted** from the public release. Nothing was deleted from the private source archive; this file documents every category excluded from the public GitHub release.

---

## Reports outside the combined ranking

P2g and P2h have open proof gaps. Counterexamples refute the cone formulas in W24.6, and the surviving multipartite result remains unranked. W36.3 is a reviewed special case counted under R011. W2.6 is a historical verification of a theorem already proved by Dong, with its [Lean-checked proof and certificates](partials/wave-2-6-helly-five-all-dimensions/PROOF.md) retained. The [reports and reasons](integration/COMPARISON.md#unranked-entries) remain available along with the proofs.

## 1. Prior-art & earlier public-repo overlaps (omitted completely)
- **30 earlier `FlareZ123/sniper` overlaps** (committed before our corresponding private drafts):
  `Wave 6.1`, `15.1`, `15.2`, `18.5`, `25.1`, `25.6`, `26.4`, `29.8`, `30.5`, `31.4`, `33.4`, `33.5`, `33.6`, `37.5`, `38.5`, `38.6`, `38.7`, `38.8`, `39.1`, `39.2`, `39.7`, `40.4`, `40.8`, `41.5`, `43.1`, `50.5`, `58.5`, `59.1`, `59.4`, `59.8`.
- **14 prior-implied / subsumed slots from internal + Sniper triage:**
  `Wave 1.4`, `5.1`, `13.8`, `14.3`, `16.5`, `17.2`, `19.5`, `20.1`, `20.3`, `24.1`, `34.6`, `39.5`, `42.8`, `54.8`.
- **16 unresolved Sniper overlap holds** (conservatively omitted rather than risked):
  `Wave 1.3`, `13.3`, `19.2`, `19.4`, `19.6`, `21.3`, `21.4`, `23.5`, `23.7`, `31.5`, `31.7`, `39.4`, `53.6`, `55.3`, `56.3`, `58.4`.
- **4 main-shelf omissions caught in final pre-release literature review:**
  - `Wave 5.8` — Bosek–Felsner–Knauer–Matecki obstruction already implied by CSR 2012 Fig. 3 / Remark 1 and `trureturing-mdbook`.
  - `Wave 5.4` — Brignall–Ekhad–Smith–Vatter Problem 10 literal injection & exact surplus already solved in Sniper (Dec 1, 2026).
  - `Wave 45.2` — MO 18234 planar finite-trap non-D-finiteness already follows from Uchiyama (2016) + Flajolet–Gerhold–Salvy (2005).
  - `Wave 50.7` — Liu–Zhang locally path density superseded by Sniper A13 (Dec 7) near-quadratic lower bounds.
- **5 secondary-shelf omissions caught in final literature & hold reviews:**
  - `Wave 59.3` — MO 514640 exact value 10 already settled in Hexagon `2612.00866` (Dec 2) + Lean `PR #181828`.
  - `Wave 9.4` — `arXiv:2410.11194` superseded by Palomar's stronger `a+b+3` disproof (Dec 8, Lean + Zenodo).
  - `Wave 18.3` — `Av(123)` consecutive-pattern frequencies already in Sniper Dec 1 commit `1ef95e5`.
  - `Wave 16.4` — Worley #51 finite-cover criteria already solved in Sniper Dec 2 commit `b229eff`.
  - `Wave 42.4` — MO 496768 corrected identity and equivalent tail recurrence already posted by Peter Taylor.
- **6 Post-Wave Audit targets marked `Prior` or `Evaluation only`** (`1.3`, `1.4`, `1.6`, `A1`, `B7`, `C6`), plus open/incomplete negative-obstruction audit targets (`1.2`, `1.5`, `2.1`, `2.4`, `2.6`, `A2`, `A5`, `B9`, `B11`, `B12`, `C1`, `C2`, `C4`, `C5`, `D8`–`D12`).

## 2. Original collection’s Q4-2026 preprint cutoff (`arXiv:2610.*`–`arXiv:2612.*`)
- **12 clean non-parallel Q4-2026 drafts:** Withheld out of courtesy to active authors and listed by SHA-256 hash only in [`WITHHELD-Q4-2026.md`](WITHHELD-Q4-2026.md) (`Wave 21.5`, `21.7`, `21.8`, `22.4`, `23.4`, `25.2`, `26.8`, `29.4`, `30.1`, `57.1`, `57.2`, `57.3`).
- **5 Sniper-overlapping Q4-2026 drafts (neither published nor hashed):** `Wave 23.2`, `25.3`, `25.4`, `25.5`, `30.7` (plus the omitted Q4-2026 `arXiv:2612.06800` section of `Wave 27.8`).
- **20 Q4-2026-derived self-posed / secondary drafts omitted completely:** `Wave 11.H'`, `17.1`, `21.1`, `21.6`, `23.3`, `25.7`, `25.8`, `26.3`, `27.1`, `27.2`, `27.5`, `27.6`, `28.1`, `28.2`, `29.2`, `30.4`, `30.6`, `31.1`, `31.3`, `34.1`.

## 3. Superseded, duplicate, or low-value material
- **Superseded by Post-Wave Audit completions/partials (merged, not double-counted):** `Wave 4.1`, `11.F'`, `14.6` (bundled inside `Audit B8`), `36.7`, `42.7`, `48.2`, `49.2`, `52.1`, `58.1`, `59.5`, plus internal duplicate `Wave 18.1` (merged into `Wave 13.6`) and `Audit 2.2` (merged into `Wave 60.7`).
- **Pure finite TheoremDB / brute-force benchmark sweeps:** Stated Tier 4 (`Stated #217+`) and `Wave 39.6` (Rule 110 30-cell finite sweep).
- **Low-value partial fragments & padding:** Partials `#070–#150`, Proposed `#057+`, padding slots (`Wave 13.5`, `16.1`, `58.7`), unfinished Wave 61 scratch files, and raw screening/session logs.
- **Earlier `@aadrianvv` contributions to `1337isnot1337/solved-conjectures`:** Kept exclusively in that repository and not copied or counted here.

---

## 3a. Removed after release by the verification campaign (December 2026)
- `Wave 2.3` (rowmotion homomesy on trapezoids; removed 12 Dec 2026): the same theorem, in a stronger form, is Theorem 1 of Z. He, Zenodo `10.5281/zenodo.24668302` (30 Nov 2026).
- `Wave 11.C` (bijection for P_k avoiders; removed 12 Dec 2026): the formula and its proof are Gao–Kitaev, Electron. J. Combin. 26(3) P3.26 (2019), Thm 2.5.
- `Wave 54.7` (flattened Stirling permutations with equal run lengths; removed 12 Dec 2026): the same product formula is in Z. He, Zenodo `10.5281/zenodo.24700487` (1 Dec 2026).
- `Wave 56.2` (recognizing Rubey pipe-dream tableaux; removed 12 Dec 2026): a stronger recognition result is in Z. He, Zenodo `10.5281/zenodo.24668530` (30 Nov 2026).
- `Wave 10.5` (four-rotation pattern chains; removed 12 Dec 2026): the same enumeration, by the same method, is in Z. He, Zenodo `10.5281/zenodo.24668602` (30 Nov 2026).
- `Wave 19.3` (self-posed asymptotics of low Ehrhart coefficients of polygons; removed 12 Dec 2026): the same asymptotic theorem, with an exact sign pattern, is in B. Zuo, Zenodo `10.5281/zenodo.24554683` (26 Nov 2026).
- `Wave 8.6` (grid sets with no five coplanar points; removed 12 Dec 2026): its lower bound is weaker in every dimension than Theorem 1.1 of Ghosal–Goenka–Keevash, arXiv:2509.06935 (Sep 2025; Discrete Comput. Geom. 2026), and the "sharp order N² in dimension four" in its index line was not proved in the entry.
- `Wave 53.3` (the cyclotomic block matrix of MathOverflow 511647; removed 12 Dec 2026): the whole theorem, with the same conjugating basis, is Theorem 1.1 of B. Zhang, Zenodo 10.5281/zenodo.23655610 (26 Oct 2026).
- Rescoped and moved down the ranking at the same time, with credit to the earlier work: `Wave 13.4`, `Wave 20.4`, `Wave 52.4`, `Wave 32.5`, `Wave 12.7` and `Wave 51.1`. Details: [`review/RANKING-CHANGES.md`](review/RANKING-CHANGES.md); the review reports of `Wave 2.3`, `Wave 11.C`, `Wave 8.6` and `Wave 53.3` are kept in [`review/pruned/`](review/pruned/), and the comparison behind the other four removals is [`review/notes/zenodo-compare-pre-dec2.md`](review/notes/zenodo-compare-pre-dec2.md).

---
- **Wave 53.3:** Removed. Bohao Zhang’s [26 October 2026 report, Theorem 1.1](https://doi.org/10.5281/zenodo.23655610) already establishes the symmetric-square conjugacy and cyclotomic characteristic polynomial for the same matrix. [Review](review/pruned/wave-53-3.md).

## 4. Items narrowed and demoted before release (5 items)
Rather than stretch narrow residuals as headline solves, these 5 items were narrowed before release, with explicit credit to the overlapping prior work. They were first placed in a secondary shelf (`slop-corner/`); in December 2026 that shelf was merged into the main folders and the unified [ranking](RANKING.md), where each sits according to what it still adds:
- `Wave 4.7` (now in `partials/`) (Joha, Sep 24, 2026 already proved polynomiality, all even-order identities, odd-order families, and $`V(4)/V(8)`$ roots).
- `Wave 47.1` (now in `results/discrete-geometry-and-tilings/`) (Dec 5, 2026 Lean PR `#174012` already solved the original $`M=9n`$ problem; only variable-$`M`$ extension remains).
- `Wave 39.3` (now in `self-posed/`) (downgraded to an explicit closed-form corollary of McNinch 2004, Wilson, and ribbon expansion).
- `Wave 41.7` (now in `results/graphs-and-algorithms/`) (June 2026 `arXiv:2606.29157` §7.1 already proved bipartite `#P`-completeness; only split-graph restriction remains).
- `Wave 43.6` (now in `partials/`) (prior MO 514904 gives tree-transfer identity and McKay/Lyons give $`27/8`$ tree entropy; retained as two-Hamiltonian-path application).

← [Back to repository root](README.md)
