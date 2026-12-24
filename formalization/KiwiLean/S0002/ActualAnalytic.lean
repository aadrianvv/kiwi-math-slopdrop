import KiwiLean.S0002.UniformBlendCore

/-! Real analyticity on the whole ambient Euclidean space, in the explicit
local-convergent-power-series formulation `AnalyticOnNhd`.  Here `ω` is the
analytic order in `WithTop ℕ∞` (distinct from the smooth order `∞`). -/
namespace KiwiLean.S0002.PhysicalFourier
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff

/-- The actual, full radial parametrization has a convergent real power series
around every ambient point, for every real interpolation and amplitude. -/
theorem interpolant_radial_analyticOnNhd (s ε : ℝ) :
    AnalyticOnNhd ℝ (radial (interpolant s) ε) Set.univ :=
  (interpolant_radial_analytic s ε).analyticOnNhd

/-- Pointwise version, without any restriction to the Euclidean unit sphere. -/
theorem interpolant_radial_analyticAt (s ε : ℝ) (x : E) :
    AnalyticAt ℝ (radial (interpolant s) ε) x :=
  interpolant_radial_analyticOnNhd s ε x (Set.mem_univ _)

#print axioms interpolant_radial_analyticOnNhd
#print axioms interpolant_radial_analyticAt
end KiwiLean.S0002.PhysicalFourier
