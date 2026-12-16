import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import KiwiLean.R400.LambdaMarkedLoops
import KiwiLean.R400.TwoOpenCoverLoops

/-!
# The actual positive circle generates its based fundamental group

Lift the explicitly parametrized positive turn along the ordinary
real-angle exponential. Its endpoint is exactly 2π. The checked
simply connected covering identifies the fundamental group with
the integral periods, so every based class is a Z-power of this
particular positive turn, not just of some unspecified generator.
-/

namespace KiwiLean.R400.BasedUnitCircleLoops

open Complex Set unitInterval
open scoped Topology
open LambdaMarkedLoops TwoOpenCoverLoops

noncomputable section

private def angleLift : C(I, ℝ) :=
  ⟨fun u => (2 * Real.pi) * (u : ℝ), continuous_const.mul continuous_subtype_val⟩

/-- The positive turn with the canonical basepoint 1. -/
def circleTurn : Path (1 : Circle) 1 where
  toFun u := Circle.exp (angleLift u)
  continuous_toFun := Circle.exp.continuous.comp angleLift.continuous
  source' := by simp [angleLift]
  target' := by simp [angleLift]

theorem circleTurn_read (u : I) : (circleTurn u : ℂ) = positiveTurn u := by
  change (Circle.exp (angleLift u) : ℂ) = positiveTurn u
  rw [Circle.coe_exp, positiveTurn]
  congr 1
  change ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I =
    (2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ)
  push_cast
  ring

private def zeroAngle : Circle.exp ⁻¹' {(1 : Circle)} := ⟨0, Circle.exp_zero⟩

private def positivePeriod : AddSubgroup.zmultiples (2 * Real.pi) :=
  ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩

private theorem turn_is_positive_period :
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroAngle
      (loopClass circleTurn) = MulOpposite.op (Multiplicative.ofAdd positivePeriod) := by
  apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq
    (Γ := angleLift)
  · rfl
  · change (2 * Real.pi) * 0 = 0
    ring
  · change (2 * Real.pi) * 1 = 2 * Real.pi + 0
    ring

/-- Every actual loop at 1 is a (possibly negative) power of the
actual positive unit circle in the based homotopy group. -/
theorem circle_loop_integer_power (p : Path (1 : Circle) 1) :
    ∃ n : ℤ, loopClass p = (loopClass circleTurn) ^ n := by
  let φ := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroAngle
  let z := (φ (loopClass p)).unop.toAdd
  obtain ⟨n, exactPeriod⟩ := AddSubgroup.mem_zmultiples_iff.mp z.2
  refine ⟨n, Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_injective zeroAngle ?_⟩
  change φ (loopClass p) = φ ((loopClass circleTurn) ^ n)
  rw [map_zpow, show φ (loopClass circleTurn) = _ from turn_is_positive_period]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zpow, MulOpposite.unop_op]
  change Multiplicative.ofAdd z = Multiplicative.ofAdd (n • positivePeriod)
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact exactPeriod.symm

end
end KiwiLean.R400.BasedUnitCircleLoops
