import KiwiLean.R400.FixedSchifferAnchored
import KiwiLean.R400.FixedSchifferMinimizer

/-!
# Distinct fixed-count minimizer exclusion from one-pole feasibility

At each critical point use only variations anchored at that point.
The active stationary weights agree by the three-point interpolation
identity, so they give a common Q and Q' for the existing contradiction.
No construction of the individual Schiffer competitor is assumed proved.
-/

namespace KiwiLean.R400.FixedSchifferOnePoleMinimizer

open Set Metric FixedMarkedFactorization FixedLocallyUnivalentMinimizer
open FixedSchifferStationarity FixedSchifferAnchored FixedSchifferMinimizer FixedRoundedMinimizer

theorem no_distinct_minimizer_of_one_pole_feasibility
    {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ} (marks : MarkedData R f a b c)
    (minimum : NoBetterCompetitor R) (feasible : OnePoleFeasible R f (markTriple a b c)) :
    False := by
  by_cases noCritical : ∀ x ∈ ball (0:ℂ) R, deriv f x ≠ 0
  · exact no_locally_univalent_distinct_minimizer marks noCritical minimum
  · push Not at noCritical
    obtain ⟨x,xIn,xCrit⟩ := noCritical
    exact no_critical_minimizer_of_active_stationarity marks xIn xCrit
      (common_weights_of_one_pole_feasible marks minimum xIn xCrit feasible)

end KiwiLean.R400.FixedSchifferOnePoleMinimizer
