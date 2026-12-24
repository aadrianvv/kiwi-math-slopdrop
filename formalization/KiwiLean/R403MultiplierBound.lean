import KiwiLean.R403PacketData
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! A bounded multiplication operator on the actual finite measure space
has an essentially bounded coefficient. Test the operator on the
indicator of the set where the coefficient exceeds its operator bound. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local notation "H" => Lp ℂ 2 μ

theorem multiplier_coefficient_bound {b : H} {D : H →L[ℂ] H}
    (hD : ∀ g : H, ∀ᵐ ω ∂μ, D g ω = b ω * g ω) :
    ∀ᵐ ω ∂μ, ‖b ω‖ ≤ ‖D‖ + 1 := by
  let C := ‖D‖ + 1
  let S : Set X := {ω | ¬ ‖b ω‖ ≤ C}
  rw [ae_iff]
  change μ S = 0
  by_contra hS
  have sm : MeasurableSet S :=
    (measurableSet_le (Lp.stronglyMeasurable b).measurable.norm measurable_const).compl
  let f : H := indicatorConstLp 2 sm (measure_ne_top μ S) 1
  have e : ∀ᵐ ω ∂μ, f ω = S.indicator (fun _ ↦ (1 : ℂ)) ω := indicatorConstLp_coeFn
  have fp : 0 < ‖f‖ := by
    change 0 < ‖indicatorConstLp _ _ _ (1 : ℂ)‖
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hS (measure_ne_top μ S)) _
  have bound : ‖(C : ℂ) • f‖ ≤ ‖D f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul (C : ℂ) f, hD f, e] with ω h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃]
    by_cases h : ω ∈ S
    · have h' : C ≤ ‖b ω‖ := (lt_of_not_ge h).le
      simpa [Set.indicator_of_mem h, Real.norm_of_nonneg (by dsimp [C]; positivity : 0 ≤ C)]
        using h'
    · simp [Set.indicator_of_notMem h]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [C]; positivity : 0 ≤ C)] at bound
  have contra := bound.trans (D.le_opNorm f)
  dsimp [C] at contra
  nlinarith

#print axioms multiplier_coefficient_bound

end KiwiLean.R403.Transfer.Action
