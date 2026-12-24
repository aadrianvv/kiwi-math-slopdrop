# S0001: Aldous's nonreversible meeting-time conjecture

[Ranked theorem](../results/analysis-probability-and-optimization/s0001-aldous-nonreversible-meeting/PROOF.md).

The endpoint [`KiwiLean.S0001.aldous_nonreversible_meeting`](KiwiLean/S0001/MeetingFinal.lean) works for every finite signed row-sum-zero continuous-time generator with nonnegative off-diagonal entries and irreducible positive-rate graph, with at least two states. It constructs positive normalized stationary mass and the single-chain, reversibilized and pair-diagonal first-passage solutions. Their respective maxima H, Hs and M are attained. The checked bounds are

- M ≤ 20 Hs;
- Hs ≤ 2(n−1) H;
- M ≤ 40(n−1) H, in particular the ranked M ≤ 160(n−1) H.

The improved factor 2 uses finite Dirichlet cut inequalities and sorted level values, not the manuscript's flow comparison. The proof checks the stationary Gram trace, heat mixing, the finite collision grid, and the continuous-time grid limit for the actual killed exponential. The expected first-passage quantities are the exact sums of the killed survival probabilities divided by a positive uniformization clock rate; existence and independence from the choice of sufficiently large rate follow from uniqueness of the finite Dirichlet equation. The [tail-integral theorem](KiwiLean/S0001/GridTailIntegral.lean) also checks that both expectations equal the convergent integral over physical time of the actual killed exponential survival (Gamma normalization and sum/integral interchange). See the [setup](KiwiLean/S0001/CutHeatSetup.lean) and [pair block](KiwiLean/S0001/CutHeatPairBlock.lean).

The known one-directional cycle witness is formalized in [CutCycle.lean](KiwiLean/S0001/CutCycle.lean): actual single-chain and meeting survival series, worst single-chain mean n−1, and worst meeting mean n²/8 on even n, proving the sharp linear order in state count. This lower-order witness is credited to Aldous, not claimed novel.

No discrete-time simultaneous-meeting, optimal universal constant, or coalescence claim is made. The endpoint and sharpness use only `propext`, `Classical.choice`, and `Quot.sound`.

The 48-module cold replay using the pinned toolchain exited successfully with warnings as errors and `--error=hasSorry`; [transcript](replays/s0001-cold.log). Replay the exact closure from this directory using `bash replays/check-s0001.sh` after preparing the pinned dependency cache.
