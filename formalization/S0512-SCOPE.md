# S0512 formalization scope

Status: 🟡 complete finite-law ranked closure, including the literal fixed-prior supremum and every attaining regime; extension to the manuscript’s general probability spaces remains open.

## Checked statements

`KiwiLean/S0512/Dual.lean` defines the manuscript’s high forecast `l+d`, denominator, dual coefficients, and three-pair prior. It proves:

- `one_sub_dualC_mul_denom`: `(1-c)M = d(2l+d)`.
- `capped_dual_identity`: the complete capped-case expression equals `d(y-l)^2 / (M y (y+d))`.
- `pairPrior_dual_eq`: at `p_l = 2lh/(l+h)`, the dual upper bound is exactly `p_l/h`.

`KiwiLean/S0512/FiniteLaw.lean` constructs the actual finite law on three forecast pairs `(l,h)`, `(h,l)`, `(l,l)` and two outcome values, hence eight atoms. Its masses are:

- `p_l/2` for outcome `B=1` at each off-diagonal pair;
- `(p_l/(2h))(1-h)` for outcome `B=0` at each off-diagonal pair;
- zero for `B=1` at `(l,l)` and `1-p_l/h` for `B=0` at `(l,l)`.

Under the stated positivity and denominator hypotheses, the module proves every mass is nonnegative, the total mass is one, and the `B=1` mass is exactly `p_l`. `calibrated_forecastX` and `calibrated_forecastY` prove the calibration equation at every real forecast value in the product form `E[B·1_{X=x}] = xP(X=x)`, and similarly for `Y`; no division by a zero-probability conditioning event is hidden. `disagreementMass_eq` proves the disagreement probability is `p_l/h` when `d>0`.

`finite_law_dual_eq` identifies this disagreement probability with the dual upper bound, and `finite_law_spec` packages nonnegativity, total mass, prior, both calibrations, disagreement, and dual equality into one checked theorem.

`KiwiLean/S0512/General.lean` now provides the general finite-law expectation API. `PointCalibrated` uses fiberwise product-form calibration at every real forecast value, and `pointCalibrated_of_product` converts the equivalent indicator-sum form. `correction_eq_zero` proves that every calibrated correction expectation `(B-X)f(X)` vanishes by grouping atoms into forecast fibers, without dividing by zero-probability events. `expectation_dual_bound` proves the dual expectation inequality from nonnegative masses, total mass one, calibration of both forecasts, and an explicit pointwise dual inequality. `forecast_ne_zero_of_calibrated` proves that a positive-mass `B=1` atom has nonzero forecast, and `expectation_dual_bound_of_support` applies the pointwise inequality only on the support, as required by the almost-sure manuscript statement.

`KiwiLean/S0512/DualPointwise.lean` defines the manuscript’s `q_L`, `q`, `f`, and `r` functions and proves `x f(x) = q(x)`, both outcome reductions, the high-forecast formula `r(x) = max((c/2-1)(1-x)/x, -a/2)`, and the global lower bound `-a/2 ≤ r(x)` on `[0,1]`. It proves `lowQ` nonnegativity from the exact dual hypothesis, `q ≤ c/2`, and monotonicity of `lowQ` by cross-multiplied ratio estimates. Every `B=0` case and every `B=1` case is now proved, including both capped and uncapped discrepancy subcases. `dual_parameter_facts` derives positive denominator, `d ≤ a`, `0 ≤ c`, and `c ≤ 1` from `0 ≤ l ≤ 1-d`, and `dual_pointwise_of_domain` packages the complete pointwise inequality under the manuscript’s exact domain.

`KiwiLean/S0512/DualExpectation.lean` combines that pointwise theorem with calibration and the support-form expectation bound. `calibrated_dual_expectation_bound` proves manuscript equation (3) for an arbitrary finite law with nonnegative masses, total mass one, both calibrated forecasts in `[0,1]`, and the stated dual hypothesis. No independence assumption or separate zero-forecast hypothesis is needed.

`KiwiLean/S0512/Regimes.lean` proves the exact feasibility equivalence `dual_bound_iff_feasible`, the factorization `feasiblePoly = 2(l-e)^2 + 1-3e`, and the threshold characterization for `e > 1/3`. It proves strict monotonicity and roundtrips for `pairPrior` and `pairRoot`, with `pairPrior(e) = S` and `pairRoot(p)` in `[0,e]` for `p ∈ [0,S]`. `finite_law_nonlinear` constructs the actual calibrated eight-atom attaining law with prior `p` and disagreement `nonlinearG d p` for every `p ∈ [0,S]`. For feasible `pairRoot p`, `calibrated_nonlinear_upper_of_feasible` proves the matching upper bound for every finite calibrated law; `feasiblePairRoot_of_le_thresholdP` discharges feasibility throughout `p ≤ p₀` in the `d < 2/3` regime, and `feasiblePairRoot_of_e_le_third` covers `e ≤ 1/3`.

`KiwiLean/S0512/Mixing.lean` defines finite laws on `Ω₁ ⊕ Ω₂` with left mass weighted by `μ` and right mass by `1-μ`. It proves nonnegativity for `μ ∈ [0,1]`, preservation of total mass one, and exact affine formulas for expectation, prior, and disagreement. The filtered forecast-fiber mass and outcome formulas prove that mixing preserves `General.PointCalibrated` for both forecasts.

`KiwiLean/S0512/Law.lean` bridges the eight-atom construction to `General` laws on `ForecastAtom × Bool`, including total mass, prior, both calibrations, and disagreement. `KiwiLean/S0512/Reflect.lean` defines `(B,X,Y) ↦ (1-B,1-X,1-Y)` and proves exact prior `1-π`, unchanged disagreement, preserved forecast bounds, and fiberwise calibration without denominators.

`KiwiLean/S0512/Construction.lean` packages these as `FiniteAttainingLaw`, with constructors for the nonlinear law, reflection, and arbitrary calibrated mixtures. It proves the scalar mixing-weight interval and prior identities, `P = 1-S`, and `nonlinearG d S = S`. `flatFiniteLaw` now constructs an actual finite calibrated attaining law with prior `p` and disagreement `S` for every `p` between `S` and `P`, in either order, including the degenerate `S = P` case. This covers all flat attaining constructions needed by both manuscript regimes; the matching unconstrained upper bound is still separate.

`KiwiLean/S0512/Threshold.lean` proves `0 < p₀ < P < 1/2` for `1/2 < d < 2/3` by a direct factored square-root inequality. It proves the threshold polynomial vanishes, derives the exact threshold dual coefficient, and shows the dual line passes through `(p₀,g(p₀))` and `(P,S)`. `dual_line_eq_affineG` identifies that line with the manuscript’s literal affine formula. `affineFiniteLaw` constructs the attaining mixture, while `calibrated_affine_upper` proves the matching bound for every finite calibrated law. Thus the complete affine regime is verified in both directions.

`KiwiLean/S0512/Supremum.lean` defines `finiteDisagreementValues d p` using every `FiniteAttainingLaw` whose prior `π` satisfies `min π (1-π) = p`, and defines `finiteFixedPriorSup d p` as its literal real `sSup`. A generic `csSup` theorem combines any `FiniteLawUpper` with any attaining member. Reflected upper bounds handle both prior orientations. Seven regime theorems prove the nonlinear, affine, flat, and endpoint suprema, and `s0512_finite_ranked_closure` packages the entire finite-law ranked statement: both endpoints and the exact nested piecewise formula for every `1/2 < d < 1` and `0 ≤ p ≤ 1/2`.

`KiwiLean/S0512/Unconstrained.lean` proves the independent unconstrained upper bound `S` without citing Burdzy–Pal as a premise. For `e = 1-d` and `A = 1+e`, its explicit dual is `f = 1/A` on `[0,e]`, `f = 0` on `(e,d)`, and `f = -1/A` on `[d,1]`, with `a = c = S`. Global bounds `q(x) ≤ e/A` and `r(x) ≥ -e/A` handle non-discrepancy; on a discrepant low/high pair the two sides reduce exactly to `y-x ≥ d`. `calibrated_unconstrained_upper` therefore proves disagreement `≤ S` for every finite calibrated law. Together with `flatFiniteLaw`, this completes both directions of every flat range on finite laws.

`KiwiLean/S0512/Endpoints.lean` proves both endpoint formulas on finite laws. At `d = 1`, positive-mass forecast-zero atoms force `B = 0` and forecast-one atoms force `B = 1`, so every unit-gap atom has mass zero; `disagreement_one_eq_zero` proves the upper bound and `oneFiniteLaw` supplies constant-forecast attaining laws. At `d = 1/2`, the special dual with `a = 2`, `c = 0`, and `q(x) = -1_{x ≥ 1/2}` proves disagreement at most `2π`; reflection strengthens this to `2 min(π,1-π)`. `halfBaseFiniteLaw` and `halfFiniteLaw` attain `2p` for every `0 ≤ p ≤ 1/2` by mixing `(B,B,1/2)` with the zero law.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0512.sh
```

The script builds the pinned dependencies, checks source hashes, compiles `Dual.lean`, `FiniteLaw.lean`, `General.lean`, `DualPointwise.lean`, `DualExpectation.lean`, `Regimes.lean`, `Mixing.lean`, `Law.lean`, `Reflect.lean`, `Construction.lean`, `Threshold.lean`, `Endpoints.lean`, `Unconstrained.lean`, and `Supremum.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints 142 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The complete finite-law ranked statement is now proved, including the literal supremum and finite attaining distributions in every regime. The only remaining ranked-scope obligation is extension from arbitrary finite laws to the manuscript’s general probability spaces; no ✅ full closure is claimed while that extension is unformalized.
