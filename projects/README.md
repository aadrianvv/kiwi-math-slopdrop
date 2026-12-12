# Deep Multi-Theorem Project Packets (3 Projects)

These three self-contained multi-file packets each represent an extended proof-and-verification campaign with dedicated internal audits, supporting lemma chains, and bundled verification code. Each project's `README.md` opens with its 2026-12-09 pre-release scope boundaries and explicit baseline credits.

> **Status Legend:** `⬜` written proof · `⚙️` bundled checks the proof does not depend on · `🖥️` computer-assisted proof · `🟡` partial Lean 4 · `🟢` partial Lean 4 + computer checks complete the argument · `✅` fully verified in Lean 4

| ID | Field | Target Problem | Core Scope (See Project README for Full Baseline Credits) | Status |
|---|---|---|---|:---:|
| [**P1**](colorful-convex-partitions/README.md) | Discrete geometry and tilings | [Holmsen–Kynčl–Valculescu (2016), Conj. 3 (arXiv:1602.02264)](https://arxiv.org/abs/1602.02264) | **[Colorful Convex Partitions (Holmsen–Kynčl–Valculescu)](colorful-convex-partitions/README.md)** — Prime-group existence for all feasible finite profiles, new 3D coverage regimes, clustered-majority theorem, and exact first-cut binary recursion obstructions. | 🖥️ |
| [**P2**](speyer-g-polynomial-and-panzer-n2/README.md) | Posets, set systems and topology | [Speyer (2006/2009, arXiv:math/0603551); Fink–Shaw–Speyer (2024); Panzer (2025, arXiv:2506.18788)](https://arxiv.org/abs/math/0603551) | **[Speyer’s g-Polynomial Positivity & Panzer’s N₂ Formulas](speyer-g-polynomial-and-panzer-n2/README.md)** — Quadratic nonnegativity and connected-minor monotonicity for all matroids, nominal penultimate nonnegativity, coefficientwise positivity through nominal degree five and cubic nonnegativity through six, and uniform proofs of Panzer’s N₂ formulas for K_{3,n}, K_{1,1,1,n}, and K_n. The rank-six quartic and balanced antepenultimate remain proposed. | 🖥️ |
| [**P3**](sarkozy-sos-problem-7-1/README.md) | Number theory and additive combinatorics | [Sárközy–Sós Problem 7.1 (cf. Hegarty 2008, Cilleruelo–Rué 2009, Rué–Spiegel 2020, Táfula 2026)](https://arxiv.org/abs/1802.07597) | **[Sárközy–Sós Problem 7.1 (Eventually Constant Ordered Representations)](sarkozy-sos-problem-7-1/README.md)** — Classification of positive coefficient lists in every arity >= 3 with attainable constants and onset algorithm, ordered zero-total existence & sharp large-constant divisor, signed lengths 2–4 outside the named opposite-pair family, and c >= 88 lower bound in the loopless quartic progression. | 🖥️ |

> **Notes:** In `P2` (`speyer-g-polynomial-and-panzer-n2`), the three replay `.zip` archives under `finite/` (~12 MB compressed) unpack to ~59 MB of verification logs and catalogues. In `P3` (`sarkozy-sos-problem-7-1`), the verification scripts (`verify_125.py`, `verify_fillers.py`, `verify_finite_quartics.py`) live at the project root rather than in a `checks/` subfolder.

← [Back to repository root](../README.md)
