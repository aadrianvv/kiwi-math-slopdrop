# R007: what the Gaussian reference now certifies

This is a checkpoint, **not** a full formalization of the graphical-partition or two-partition equivalents. The finite reference is a genuine cutoff of the driving white noise, not the stationary process restricted to a compact time interval.

Put $g_t(x)=2^{-1/2}\exp(-|x-t|/2)$. For an isonormal real white noise $J$, the finite process is $U_T(t)=J(1_{(0,T]}g_t)$. Write $F(T)$ for its probability of staying nonpositive on all of $[0,T]$. The stationary law has covariance $r(h)=(1+|h|/2)e^{-|h|/2}$; let $G(T)$ be its corresponding hard survival probability.

## Strict results

* [The common exponent and both amplitudes](KiwiLean/R007/ReferenceRatePositive.lean) satisfy $F(T)\sim C e^{-\theta T}$, $G(T)\sim D e^{-\theta T}$, and $F(T)/G(T)\to C/D$, with **$\theta,C,D>0$**. This Lean declaration uses the actual rational monitoring grid. [Continuous monitoring](KiwiLean/R007/FiniteReferencePrefactor.lean) supplies a measurable, sample-continuous modification on the same space and the genuinely all-times version for $F$; there is no separate independence assumption between the monitoring times. The stationary Gaussian position is the repeated-pole OU readout. [Separate, source-bound axiom audit](audit/r007-gaussian/ReferenceRatePositive-strict.json).
* For the specific signed boundary profile $b_T(t)=e^{-t/2}+e^{-(T-t)/2}$, the [pin amplitude theorem](KiwiLean/R007/ActualPinAmplitudes.lean) gives one positive, monotone, continuous, log-concave amplitude function $d\mapsto C(d)$, even for moving levels $d(T)\to d$. This is a soft wall of a specific shape, not an unrestricted soft wall.
* [The single-unit barrier estimate](KiwiLean/R007/FiniteBlockPrice.lean) is uniform in the window, the moving unit location and all nonnegative outside barriers. [The center shell support](KiwiLean/R007/CentralShellSupport.lean) holds in both directions around an arbitrary point; a single interval hypothesis was not silently applied to a disconnected shell.
* [The all-size relative soft-wall upper bound](KiwiLean/R007/SoftWindowBound.lean) is uniform for $T\ge1$ and every nonnegative baseline $k$: adding $D e^{-\eta\min(t,T-t)}$ costs at most $B_\eta(1+D)^{\alpha_\eta}$ times the original survival probability, not an absolute error. [The center-localized analog](KiwiLean/R007/CentralSoftWindow.lean) places the same type of bump at any moving position in the window. These are inequalities, not a proof here of an asymptotic amplitude for every soft wall.

### Why the first conclusion is stronger than an exponent

The finite and stationary fields have different boundary noise. Independence of two exterior Gaussian pins, comparison of pin boxes, log-concavity of finite survival, and the actual killed OU semigroup identify the finite positive amplitude. The proof that the common rate is *strictly* positive is independent: on an explicit sparse sample the sum of $m$ centered unit Gaussians has second moment at most $2m$; if all are negative yet their sum stays small, many are within a short interval of zero, contradicted by the one-point Gaussian anti-concentration bound. These steps do not assume independence of the samples. See [sparse vanishing](KiwiLean/R007/StationarySurvivalVanishes.lean) and [ratio transfer](KiwiLean/R007/ReferenceRatio.lean).

### Not implied

The actual discrete partition probabilities require comparison with geometric/exponential wings, the conditioning on one or two exact integer sizes, and the relevant endpoint tests. The finite white-noise statements alone do not supply these steps. The general fixed soft profile, local conditional-moment domination, and marked endpoint convergence should be counted as verified only when their own end-to-end proofs and immutable native receipts are present.
