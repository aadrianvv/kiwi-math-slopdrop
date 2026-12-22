# P2. Speyer coefficients and Panzer identities

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 43** — 11 chapters.

Quadratic positivity in all ranks and special graph identities have independent value.

[Supporting notes, data and checks](../../integration/FILES.md#p2)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 4. Flagships** (1) | | | |
| **1201.** | [Speyer’s quadratic coefficient in every rank](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) | P2a | ✅ | [✓](../../review/reports/p2a.md#5-prior-work) |
| | **Tier 5. Major advances** (2) | | | |
| **1621.** | [Speyer’s nominal penultimate coefficient in every rank](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | P2b | ✅ | [✓](../../review/reports/p2b.md#5-prior-work) |
| **1702.** | [Panzer’s two identities for Speyer polynomials of graphs](../../projects/speyer-g-polynomial-and-panzer-n2/p2m-panzer-identities.md) | P2m | ⚙️ | [✓](../../review/reports/r155.md#5-prior-work) |
| | **Tier 6. Strong general results** (3) | | | |
| **1827.** | [Low-rank Speyer positivity through five; cubic through six](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | P2c | ✅ | [✓](../../review/reports/p2c.md#5-prior-work) |
| **1856.** | [Panzer’s second invariant for three graph families](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) | P2d | 🖥️ | [✓](../../review/reports/p2d.md#5-prior-work) |
| **1856.** | [Clone-block, terminal-block and ordinary-flat identities](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md) | P2e | ⚙️ | [✓](../../review/reports/p2e.md#5-prior-work) |
| | **Tier 8. Strong specialized results** (1) | | | |
| **1986.** | [Positivity for structured short-circuit and cocircuit families](../../projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md) | P2f | ⚙️ | [✓](../../review/reports/p2f.md#5-prior-work) |
| | **Tier 11. Specialized completions and partials** (3) | | | |
| **2098.** | [Crowding vanishing and the size-excess-two top coefficient](../../projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md) | P2k | ⚙️ | [✓](../../review/reports/p2k.md#5-prior-work) |
| **2103.** | [Two-ray, line-color and interface proof tools](../../projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md) | P2i | ⚙️ | [✓](../../review/reports/p2i.md#5-prior-work) |
| **2103.** | [Binary rank-seven quintic in specified triangle patterns](../../projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md) | P2j | 🖥️ | [✓](../../review/reports/p2j.md#5-prior-work) |
| | **Tier 14. Companions and limited advances** (1) | | | |
| **2165.** | [Complete finite matroid replays](../../projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md) | P2l | 🖥️ | [✓](../../review/reports/p2l.md#5-prior-work) |

---

<!-- original project guide -->

> **Project ID:** `P2` · **Shelf:** Deep Project Packet · **Field:** Posets, set systems and topology
> **Primary Source:** [Speyer (2006/2009, arXiv:math/0603551); Fink–Shaw–Speyer (2024); Panzer (2025, arXiv:2506.18788)](https://arxiv.org/abs/math/0603551)
> **Verification Status:** Mixed by result. The full quadratic, nominal penultimate, and low-rank results in the table are checked in Lean 4; see the linked proof rows. Other parts have separate evidence and scope.
> **Archive note:** The three replay `.zip` archives inside `finite/` (~12 MB compressed) unpack to roughly 59 MB of finite verification logs and catalogues.
> **Release Scope & Prior-Work Credit (2026-12-09 Literature Review):** Bibliography fixed from earlier mangled arXiv ID to Speyer (arXiv:math/0603551) and Panzer (arXiv:2506.18788 §§3–4). Credits Fink–Shaw–Speyer v2 (arXiv:2411.19521v2), Berget–Fink (arXiv:2412.11759), and Gao–Xie (2026, arXiv:2609.35550) for nominal top, conditional consequences, split matroids, and known small rank/corank. Here d = min(rank, corank); Panzer’s N₂ formulas are prior predictions/computations (our contribution is proposed uniform proofs). Full all-rank Speyer positivity is NOT claimed.
>
> **Correctness-review status (2026-12-09):** The quadratic, nominal penultimate, low-rank cubic and Panzer proofs passed the correctness checks described below. The **rank-six quartic** remains a **proposed proof**. The [verification update](rank-six/rank-six-verification-update-2026-12-09.md) records the mixed-deletion and rank-four seed repairs, the check of the negative-term cases, and how the simultaneous weights are used. The integrated argument has not been independently cleared. The **balanced antepenultimate** remains a separate proposed proof pending specialist review of its local specialization steps. Finite catalogues do not certify either general claim. Optional regression scripts mentioned in older working notes (`verify_speyer_all_flat_free_extension.py`, `verify_independent_attachment_fano_family.py`, `verify_speyer_line_color_additivity.py`, `search_speyer_line_penultimate_remainder.py`, `verify_speyer_cubic_all_marks_both_ray_fail.py`, `verify_speyer_rank7_fano_residual_16.py`) were previously run in the private archive and are not bundled here.

---

# Speyer’s $`g`$-polynomial and Panzer’s $`N_2`$: audited proofs

This edition contains proofs, their necessary lemmas, and a verification record. Items marked proposed are included for specialist review. The audits were internal, not external peer review or a claim of publication priority.

| Result | Proof or draft |
|---|---|
| An exact positive clone-block recursion, hence reduction to clone-free minimal counterexamples | [Interchangeable blocks](proofs/clone-recursion.md) |
| The quadratic coefficient is nonnegative for every matroid and monotone under connected minors | [Quadratic coefficient](proofs/quadratic.md) · [✅ Lean](../../formalization/KiwiLean/SpeyerP2aFull.lean) |
| The nominal penultimate coefficient is nonnegative in every rank and corank | [Penultimate coefficient](proofs/penultimate.md) · [✅ Lean](../../formalization/KiwiLean/SpeyerP2bFull.lean) |
| All coefficients are nonnegative if rank or corank is at most five; the cubic is nonnegative through rank or corank six | [Low-rank consequences](proofs/low-rank.md) · [✅ Lean](../../formalization/KiwiLean/SpeyerP2cFull.lean) |
| **Proposed:** nonnegativity of the remaining quartic in rank or corank six | [Rank-six proof draft and dependency map](rank-six/rank-six-audit-map.md) |
| **Proposed:** nominal antepenultimate nonnegativity for balanced matroids | [Balanced theorem and proof chain](balanced/README.md) |
| Crowding gives a zero certificate in every coefficient degree | [Crowding vanishing](proofs/crowding.md) |
| A signed all-degree formula localizing each displaced summand’s sign to its terminal block | [Terminal-corank formula](proofs/terminal-corank.md) |
| A signed whole-polynomial convolution over ordinary flats, including its reciprocal form | [Ordinary-flat convolution](proofs/ordinary-flat.md) |
| The nominal top coefficient on $`2r+2`$ elements is determined by the dual Dilworth plane | [Size-excess two](proofs/top-excess-two.md) |
| Panzer’s $`N_2`$ predictions hold for $`K_{3,n}`$, $`K_{1,1,1,n}`$, and $`K_n`$, $`n\ge3`$ | [Graph proof](proofs/panzer-n2.md) |

Here “nominal” refers to $`d=\min(\mathrm{rk}\, M,\mathrm{corank}\,M)`$, even if the actual polynomial degree is smaller. The nominal penultimate coefficient is $`[t^{d-1}]g_M`$ for $`d\ge2`$. The already established linear and top coefficients are inputs, not claims of new results.

Neither the coefficientwise conjecture for all matroids nor Panzer’s full graph-polynomial formulas follow. The proposed rank-six argument is organized in the [linked dependency map](rank-six/rank-six-audit-map.md). Finite matroid catalogues test a specified finite domain, not all matroids.

[Structured short-circuit and paving-deletion proofs](structured-short-circuit/README.md) · [Cocircuit and interface proofs](structured-interfaces/README.md)

[Rank-seven binary quintic, specified triangle patterns](rank-seven-conditional/README.md) · [Prior-art comparison](PRIORITY.md)

[Exact abstract-interface and tree-gluing tools](structured-abstract/README.md) · [Disposition of earlier claims](CORRECTIONS.md)

[Exact line-color and two-sweep formulas; cubic mark obstruction](exact-tools/README.md)

[Verification record](VERIFICATION.md) · [Finite catalogue audit and replay](finite/AUDIT.md)
