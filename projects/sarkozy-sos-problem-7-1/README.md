# P3. Sárközy–Sós representation counts

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 32** — 7 chapters.

The positive-weight necessity theorem and attainable constants lead. Signed cases add scope under distinct restrictions.

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 3. Distinguished results** (1) | | | |
| **324.** | [Sárközy–Sós 7.1 on constant weighted representation counts](../../projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | P3a | ✅ | [✓](../../review/reports/p3a.md#5-prior-work) |
| | **Tier 5. Major advances** (2) | | | |
| **1319.** | [Zero-total forms: existence criterion and sharp divisor](../../projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md) | P3b | ⚙️ | [✓](../../review/reports/p3b.md#5-prior-work) |
| **1338.** | [Signed lists of lengths two through four](../../projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md) | P3c | ⚙️ | [✓](../../review/reports/p3c.md#5-prior-work) |
| | **Tier 6. Strong general results** (1) | | | |
| **1419.** | [Mixed-sign existence criteria in arbitrary arity](../../projects/sarkozy-sos-problem-7-1/05-signed-families.md) | P3d | ⚙️ | [✓](../../review/reports/p3d.md#5-prior-work) |
| | **Tier 8. Strong specialized results** (1) | | | |
| **1534.** | [Quartic benchmark: bound 88 and structural exclusion](../../projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md) | P3e | ⚙️ | [✓](../../review/reports/p3e.md#5-prior-work) |
| | **Tier 11. Specialized completions and partials** (1) | | | |
| **1643.** | [Composite graded fillers and prime-carry congruences](../../projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md) | P3f | ⚙️ | [✓](../../review/reports/p3f.md#5-prior-work) |
| | **Tier 14. Companions and limited advances** (1) | | | |
| **1710.** | [Quartic finite lifts, protected fillers and repair obstructions](../../projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md) | P3g | 🖥️ | [✓](../../review/reports/p3g.md#5-prior-work) |

---

<!-- original project guide -->

> **Project ID:** `P3` · **Shelf:** Deep Project Packet · **Field:** Number theory and additive combinatorics
> **Primary Source:** [Sárközy–Sós Problem 7.1 (cf. Hegarty 2008, Cilleruelo–Rué 2009, Rué–Spiegel 2020, Táfula 2026)](https://arxiv.org/abs/1802.07597)
> **Verification Status:** 🖥️ Computer-assisted in part, with computations bundled inside the packet. Lean 4 verifies the [full P3a positive-weight existence classification](../../formalization/p3a-existence/README.md), the two-way classification of prescribed constants, the least-onset procedure listing all minimizers, and the three exact onset examples with uniqueness. [Lean scope](../../formalization/SCOPES.md).
> **Verification scripts location:** Unlike standalone entries, this packet's verification scripts (`verify_125.py`, `verify_fillers.py`, `verify_finite_quartics.py`) sit directly in this project root rather than a `checks/` subfolder. Checks added in the December 2026 verification campaign are in `checks/` (see `checks/REPLAY-P3a.md` … `checks/REPLAY-P3g.md`).
> **Release Scope & Prior-Work Credit (2026-12-09 Literature Review):** Removes positive pair results (Cilleruelo–Rué 2009 / Moser) and known digit-tiling/exclusion/distinct-subset-sum ingredients (Nathanson 2007, Hegarty 2008, Rué–Spiegel 2020, Táfula 2026) from novelty credit. Onset results are (i) decidability of the least onset for every admissible positive list and attainable constant and (ii) the exact least onsets 101, 331, 201 for (1,2,32) at constants 4, 8, 16; c >= 88 is claimed only under the stated loopless-progression scope; existence for the benchmark (2,2,-3,-3) is NOT claimed.

---

# Problem 7.1: signed-off proofs

For an indexed integer coefficient list, $`R_A(n)`$ counts ordered representations of $`n`$ with all entries in the same infinite set $`A\subseteq\mathbb Z_{>0}`$. This edition contains proved results, exact finite checks, and their stated hypotheses. It is not a bundle of research drafts.

| Result | Full proof |
|---|---|
| Classification of positive coefficient lists in every length | [Positive weights](weighted-representations-all-lengths.md) |
| Exact possible positive-weight constants; least-onset algorithm and three sharp onsets | [Constants and onset](weighted-representations-constants.md) |
| Existence criterion for zero-total lists, with the sharp divisor of sufficiently large attainable constants | [Zero-total forms](01-ordered-total-zero.md) |
| General gcd, zero-sum and prime-carry obstructions | [Necessary divisibility](04-ordered-divisibility.md) |
| Mixed-sign existence and all large constants when $`C_0=1`$ (includes distinct weights and coprime sign totals) | [Arbitrary-arity families](05-signed-families.md) and [the zero-total proof](01-ordered-total-zero.md) |
| Classification in signed lengths two and three, with exact constants for the specified binary and repeated-triple cases | [Pairs and triples](signed-pairs-and-triples.md) |
| Signed four-coefficient existence, except the stated unresolved opposite-pair family | [Four coefficients](mixed-sign-arity-four.md), including [an exact construction for $`(1,1,-q,-q)`$](mixed-sign-quadruple.md) |
| Lower bound 88 in the loopless quartic progression and exclusion of eight-edge residual graphs when $`c\le92`$ | [Bound and exclusion](mixed-sign-quartic-loopless-88-and-eight-cycles.md), with the [structural proof](quartic-loopless-structural-proof.md) |
| Exact conditional 8/12 quartic increments and an obstruction to one specific increasing repair | [Fillers](mixed-sign-quartic-role-separated-fillers-8-12.md), [protected site](06-protected-site-obstruction.md) |
| The specific six-label seed cannot be kept fixed and cleaned through all first sixteen upper shadows by an above-maximum extension | [Monotone-shadow obstruction](monotone-shadow-obstruction.md) |
| Exact finite clean lifts and shared/in-band repairs | [Universal lift](mixed-sign-quartic-universal-clean-lift.md), [dyadic bound of 48](mixed-sign-quartic-dyadic-clean-reservoir.md), [shared 58/64](mixed-sign-quartic-shared-parameter-58-64.md), [three protected targets](quartic-three-protected.md), [first-shadow in-band repair](mixed-sign-quartic-first-shadow-and-in-band-repair.md) |
| Explicit composite eventual divisors with a cyclic full occupancy test; a fixed-target prime-power congruence and converse; the one-positive repair theorem in [prime carries](mixed-sign-prime-carries.md) | [Composite graded fillers](mixed-sign-composite-graded-fillers.md) with the [carry certificate](universal-carry-certificate.md) and [full scheduling proof](composite-scheduling.md) |

Read the [proof audit](AUDIT.md) and run the checked finite examples with `python3 verify_125.py`, `python3 verify_fillers.py`, and `python3 verify_finite_quartics.py`. The bound 88 applies to the benchmark $`(2,2,-3,-3)`$, but neither that bound nor the eight-edge exclusion settles whether an eventual constant exists there.

[Prior-art comparison](PRIORITY.md) · [Corrections to the earlier inventory](CORRECTIONS.md)
