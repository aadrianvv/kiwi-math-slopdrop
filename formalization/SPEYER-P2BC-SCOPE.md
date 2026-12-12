# Speyer: penultimate and low-rank positivity in Lean

The statements use the same actual g-polynomial as [P2a](KiwiLean/SpeyerP2aFull.lean),
defined by the Fink–Speyer basis-cone formula. Write d = min(rank M, corank M).

| Ranked result | Lean entry point | Scope |
|---|---|---|
| [P2b](../projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | [`speyer_penultimate_nonnegative`](KiwiLean/SpeyerP2bFull.lean) | The coefficient of degree d − 1 is nonnegative for every finite matroid with d ≥ 2. Here d need not be the actual degree. |
| [P2c](../projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | [`speyer_small_nominal_degree_nonnegative`](KiwiLean/SpeyerP2cFull.lean) | All coefficients are nonnegative for d ≤ 5, and the cubic is nonnegative for d ≤ 6. The rank-six quartic is not included. |

## Proof map

- The top-coefficient input is proved from the finite matroid localization and
  Dilworth construction, including deficient-rank and disconnected cases.
- [`P2bGlobalPositiveGroup`](KiwiLean/SpeyerP2bcSupport/P2bGlobalPositiveGroup.lean)
  rewrites the signed sum over flats as a sum over positive-excess terminal groups.
  The balanced components cancel.
- [`P2bSenderReceiverCorrespondence`](KiwiLean/SpeyerP2bcSupport/P2bSenderReceiverCorrespondence.lean)
  gives an exact correspondence between nonzero source cells and eligible receiver terms.
  [`P2bReceiverGlobalTerm`](KiwiLean/SpeyerP2bcSupport/P2bReceiverGlobalTerm.lean) matches each
  sign and weight, and [`P2bReceiverSums`](KiwiLean/SpeyerP2bcSupport/P2bReceiverSums.lean)
  evaluates the resulting Boolean sums.
- [`P2cConditionalComplete`](KiwiLean/SpeyerP2bcSupport/P2cConditionalComplete.lean)
  connects the cubic and rank reductions to P2b. The rank-six circuit bound is
  proved by circuit elimination, not by SAT or enumeration.

## Replay

From `formalization/`, with the pinned Lean and mathlib installation:

```sh
bash replays/check-speyer-p2b.sh
bash replays/check-speyer-p2c.sh
```

A first build of the shared support is substantially larger than replaying the
two entry points once it is compiled. Both entry points print their axiom
dependencies: `propext`, `Classical.choice`, and `Quot.sound`. The finite checks
in the written proof packet are independent sanity checks, not premises.
