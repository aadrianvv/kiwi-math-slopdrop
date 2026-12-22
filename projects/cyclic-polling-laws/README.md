# P20. Joint queue lengths and fluid limits in cyclic polling

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 39** — 2 chapters.

One result determines the joint queue-length transforms under mixed service. The other identifies a deterministic cycle and a uniform waiting-time limit under renewal arrivals, and shows where the Poisson branching assumption fails to transfer.

[Supporting notes, data and checks](../../integration/FILES.md#p20)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 3. Distinguished results** (1) | | | |
| **835.** | [Deterministic cycles and waiting-time limits for renewal polling with large switch-overs](../../projects/cyclic-polling-laws/renewal-large-switchovers/PROOF.md) | P20b | ⬜ | [✓](../../review/reports/r235.md#5-prior-work) |
| | **Tier 4. Flagships** (1) | | | |
| **1296.** | [Joint queue-length transforms for gated and one-limited polling](../../projects/cyclic-polling-laws/gated-one-limited/PROOF.md) | P20a | ⬜ | [✓](../../review/reports/r234.md#5-prior-work) |

---

<!-- original project guide -->

A single server visits queues in a fixed cyclic order. In the classical Poisson branching model, the customers present at a visit can be replaced by independent random groups of customers. [Boon, Boxma and Winands (2011)](https://arxiv.org/abs/1408.0142) ask what can still be determined when either the service rule or the arrival process prevents this argument.

- [Gated and one-limited service](gated-one-limited/PROOF.md) keeps Poisson arrivals but allows only one service per visit at one of the two queues. The result determines both stationary joint queue-length generating functions at visit beginnings. The [centered reconstruction](gated-one-limited/CENTERED.md) gives a uniform error bound. Conversion to arbitrary-time transforms is prior work, including [Boxma, Kella and Kosiński](https://pure.tue.nl/ws/portalfiles/portal/3402676/716454.pdf#page=6).
- [Large switch-overs with renewal arrivals](renewal-large-switchovers/PROOF.md) replaces Poisson input by independent renewals. In stationary systems with gated or exhaustive visits, or more generally with the stated replacement proportion, the scaled cycle becomes deterministic and a typical arrival's waiting time has a uniform limit. A separate example shows why a property verified only under Poisson input cannot automatically be transferred to other arrivals.

The first result is an exact transform solution at fixed parameters. The second is a limit theorem as deterministic switch-over times grow. Neither implies the other.
