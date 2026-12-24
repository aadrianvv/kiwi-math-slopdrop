# R007 finite-window Gaussian survival: staging only

No module added in this commit is certified; this branch is a backup of source in active elaboration. Do not count this as an unconditional persistence theorem or a completed ranked entry. The precise checked base is [b6c6a0b](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/b6c6a0baf97f9f8c1bb6aab1617e4b6156fc34a2); its two-anchor transfer and the inherited Gaussian kernel, realization, endpoint likelihood, and finite steering results remain distinct from the pending full application.

## Target
The positive leading constant, not just its exponential rate, for the zero-wall survival probability of the actual finite-interval white-noise integral with kernel $2^{-1/2}e^{-|s-t|/2}$. The final drafted statement compares monitoring at every real time using a continuous version. It does **not** by itself imply the discrete partition asymptotics. The $D>0$ soft barriers of the equivalent manuscript remain separate.

## Dependencies and replay
1. Exact causal endpoint-preserving dip (`InvisibleSteering`), then positive killed density (`KilledReference`), real-time Perron (`KilledReferenceFlow`) and positive probabilities for endpoint sets (`CausalRectangle`).
2. Countable singular Gaussian threshold log-concavity (`PinConcavity`, `PinStability`), probability bounds on intervals of the actual independent exterior noises (`PinSandwich`).
3. Joint covariance with the exact two endpoint projections (`PinGram`, `PinIdentification`), identify the joint countable event itself (`PinEvents`) and prove all positive rectangles have limiting mass (`PinRectangles`).
4. The purely scalar `PinRectangleLimit` then yields `FiniteReferencePrefactor`.

Pinning is never conditioning on a point. Fixed rectangles have positive probability; log-concavity controls their discrepancy as they shrink **after** taking time to infinity. To promote any stage, replay its complete dependency cone using the repository toolchain (Lean 4.35.0), fail on warnings or `sorry`, inspect endpoint axioms, and add exact source/object receipts. No changes to main, the canonical scope sheet, or verification badges in this checkpoint.
