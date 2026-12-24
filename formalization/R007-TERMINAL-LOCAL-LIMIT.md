# R007: local limit of the terminal geometric block (partial formalization)

This note concerns the final consecutive block of one partition wing. It is not a full Lean proof of the ranked graphical-partition or dominance asymptotics.

## What is proved

Let independent counts \(X_j\) be geometric on the nonnegative integers, with
\(\Pr(X_j=t)=\exp(-jt/M)(1-\exp(-j/M))\). Take a consecutive block of \(2N\) positive weights \(j\), where \(N\to\infty\), \(M/N\) stays in a fixed positive compact interval, and all \(j/M\) lie in a fixed positive compact interval. Write
\[
Q=\sum_j jX_j,\qquad m=\sum_j j\,\mathbb E X_j,\qquad s^2=\sum_j j^2\operatorname{Var}(X_j).
\]
For **every** integer target sequence with \((m-n)/s\to\xi\),
\[
s\Pr(Q=n)\longrightarrow (2\pi)^{-1/2}\exp(-\xi^2/2).
\]
Here \(s\) is the computed standard deviation, not an unspecified scale or an assumed variance limit. The less specialized theorem allows arbitrary success probabilities in a fixed compact subinterval of \((0,1)\). There is also a finite, uniform \(O(N^{-3/2})\) point-mass bound, with explicit constants, for the Boltzmann block. That upper bound does **not** require the positive lower bound on \(j/M\).

For an outside random variable \(T\) and any measurable outside test \(A\), let an independent copy of the block supply the rest of the exact size. After multiplication by \(s\), the mass of \(A\cap\{T+Q=n\}\) converges to the integral over \(A\) of the standard Gaussian density at the limiting residual shift, on a common outside probability space with almost-sure convergence of the standardized residual and eventual feasibility. This is a genuine conditioning calculation, not an assertion that the variables stay independent after fixing the size.

## Strict Lean endpoints

All names below are in `KiwiLean.R007.BlockFourier`. The branch uses the repository's pinned Lean 4.35/mathlib build and standard kernel axioms only.

| Source in `KiwiLean/R007/` | Theorem | Role |
|---|---|---|
| `BlockFourier.lean` | `consecutive_sine_energy` | Frequency-sensitive lag gives uniform damping over a complete Nyquist interval, including near resonances. |
| `BlockProduct.lean` | `block_characteristic_bound` | Applies the damping to the Fourier transform of the actual product law of integer geometric counts. |
| `TerminalAtom.lean` | `terminal_boltzmann_atom` | Explicit \(N^{-3/2}\) bound for every integer mass. |
| `GeometricGaussian.lean` | `geometric_gaussian_factor` | Exact variance and explicit cubic remainder, from the actual unbounded geometric moments. |
| `BoltzmannCLT.lean` | `boltzmann_terminal_gaussian` | Central characteristic-function convergence under the true tilt. |
| `TerminalLocalLimit.lean` | `terminal_local_limit` | Full moving-target local profile for general uniformly nondegenerate triangular rows on consecutive weights. |
| `BoltzmannLocalLimit.lean` | `boltzmann_terminal_local_limit` | Literal partition-tilt specialization, with no central or local limit postulated. |
| `FiberLikelihood.lean` | `size_fiber_weight` | Exact fiber likelihood for an arbitrary outside test. |
| `TerminalBridgeWeight.lean` | `geometric_bridge_weight` | Limit of scaled exact-size joint probabilities under nontrivial outside tests. |

The normalized conditional-law ratio for the outside test, under positive limiting total density, is `ConditionalTerminal.geometric_conditioned_outside` (the declaration is also in `KiwiLean.R007.BlockFourier`).

Existing R404 modules supplied integer Fourier inversion, a cubic Taylor remainder and a product comparison; no percolation assumption is imported into these partition results.

## Still open in Lean

The pointwise/conditional likelihood for a terminal total is **not** a functional invariance principle for the whole conditioned path. The path tightness and endpoint bridge, the joint early/late comparisons and strong approximation, and the final persistence/prefactor gluing have not been established by these modules. In particular these results supply no complete-rank badge or numerical value of the ranked constants by themselves.
