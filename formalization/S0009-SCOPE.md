# S0009 · Favourite sites and the Brownian favourite location

[The joint entry point](KiwiLean/S0009/FavouriteSites.lean) imports both
the [random walk test](../results/analysis-probability-and-optimization/s0009-shi-toth-favourite-sites/PROOF.md)
and the [Brownian tail](../results/analysis-probability-and-optimization/s0009-shi-toth-favourite-sites/shi-toth-brownian-favourite-location-sharp-tail.md).
All theorem names below are in `KiwiLean.S0009`.

## Shi–Tóth's integral test

[`iid_favourite_site_test`](KiwiLean/S0009/IIDWalk.lean) applies on any
probability space with measurable independent increments taking the
values $1,-1$ with equal probabilities. The walk starts at zero and the
[visit count](KiwiLean/S0009/Walk.lean) includes times $0,\ldots,n$.
The deterministic threshold sequence need only be positive and
nondecreasing for $n\ge1$. The sum tested is

$$
\sum_{n\ge1} \frac{\exp(-a_n^2/2)}{n a_n}.
$$

In Lean, [`term`](KiwiLean/S0009/TrialKernel.lean) contributes zero
at $n=0$. If the sum converges, almost surely every favourite is
strictly below $a_n\sqrt n$ eventually. If it diverges, almost surely
there are infinitely many common times when every favourite is
strictly above $a_n\sqrt n$. The proof includes
[existence of a favourite](KiwiLean/S0009/Witness.lean) and
[construction of the canonical walk](KiwiLean/S0009/SimpleExists.lean).

## Brownian favourite-location tail

[`favourite_location_tail`](KiwiLean/S0009/BrownianTail.lean) assumes a
standard real Brownian motion in Mathlib's sense, a continuous occupation
density $L$ at time one, and any $U$ maximizing $L$ almost surely. The
density assumption `LocalTimeOne` is the occupation formula on all closed
intervals. These are the data of the problem. The proof does not construct
Brownian local time or require uniqueness of the maximizer.

The conclusion provides positive absolute constants $c,C$ and gives,
for all sufficiently large $x$,

$$
c\,x^{-3}e^{-x^2/2}\le\mathbb P(U>x)\le C\,x^{-3}e^{-x^2/2}.
$$

The formal statement uses the outer measure of the event, so it also
applies to arbitrary maximizing selections. For a measurable selection
this is the ordinary probability. The estimate determines the power
three and leaves the leading multiplicative constant unspecified.

## Proof route

The Lean proof starts with discrete walk estimates. It controls
[almost maximal counts](KiwiLean/S0009/SoftCost.lean) and
[local stability of occupation counts](KiwiLean/S0009/Stable.lean).
[Finite-grid convergence](KiwiLean/S0009/GridCLT.lean) uses independent
blocks and the one-dimensional central limit theorem. The
[transfer argument](KiwiLean/S0009/MatchTransfer.lean) compares occupation
on spatial intervals and then approximates paths on a temporal grid.
This gives the Brownian bounds without a strong approximation theorem
for local times.

## Replay

From `formalization/`, run

```sh
bash replays/check-s0009.sh
```

The [module list](replays/s0009-modules.txt) is in dependency order.
The endpoint prints its axiom dependencies. All 124 S0009 source modules were independently re-elaborated from authenticated immutable sources on pinned Lean 4.35, with warnings treated as errors and `hasSorry` rejected; the three endpoint checks report only `propext`, `Classical.choice`, and `Quot.sound`. The [source/object receipt audit](audit/s0009-independent-replay-2026-12-26.json) records the exact source and object hashes. The additional standalone `leanchecker --fresh` replay is a separate check, not a premise of the native compilation.
