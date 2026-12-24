import KiwiLean.R007.AbstractMarkPinGap
import KiwiLean.R007.WhiteCutSupport
/-! Arbitrary measurable marks of the whole RAW interior sheet, not merely of
the position process, factor independently of the two artificial exterior pins.
The resulting additive pin error is uniform over all such marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem raw_pin_factor {ι : Type} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T d a b : ℝ) (u : ι → Driving) (hu : ∀ i, sheetSupported (Ioc 0 T) (u i))
    {F : Set (ι → ℝ)} (mF : MeasurableSet F) :
    let M := (fun w i => J (u i) w) ⁻¹' F
    P.real ((M ∩ finiteGrid J T d) ∩ whiteBox J T a b) =
      P.real (M ∩ finiteGrid J T d) * P.real (whiteBox J T a b) := by
  let v : ι ⊕ ℚ → Driving := Sum.elim u (fun q => interior T (grid T q))
  have ortho (i : ι ⊕ ℚ) (j : Bool) : ⟪v i,exterior T j⟫=0 := by
    cases i with
    | inr i => exact interior_exterior _ _ _
    | inl i =>
      cases j with
      | false => exact disjoint_sheet_inner (hu i) (restricted_support _ measurableSet_Iic 0)
          (Set.disjoint_left.mpr fun _ x y => x.1.not_ge y)
      | true => exact disjoint_sheet_inner (hu i) (restricted_support _ measurableSet_Ioi T) Ioc_disjoint_Ioi_same
  let V := {z : (ι ⊕ ℚ)→ℝ | (fun i => z (.inl i)) ∈ F ∧ ∀ q : ℚ, z (.inr q) ≤ d*boxWall T (grid T q)}
  let W := {y : Bool → ℝ | ∀ i, y i ∈ Icc a b}
  have mV : MeasurableSet V := by
    refine (mF.preimage (Measurable.of_eval (fun i => measurable_pi_apply (.inl i)))).inter ?_
    simp only [ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mW : MeasurableSet W := by
    simp only [W,ofPred_forall];exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((eval_indep law v (exterior T) ortho).measure_inter_preimage_eq_mul V W mV mW)
  rw [ENNReal.toReal_mul] at H
  exact H

theorem raw_pin_cost {ι : Type} (law : ∀ z, HasLaw ⇑(J z) (gaussianReal 0 (‖z‖₊^2)) P)
    {T ε : ℝ} (ht : 0≤T) (e : 0≤ε) (p : 0<P.real (whiteBox J T 0 ε))
    (u : ι → Driving) (hu : ∀ i, sheetSupported (Ioc 0 T) (u i))
    {F : Set (ι→ℝ)} (mF : MeasurableSet F) :
    let M := (fun w i => J (u i) w) ⁻¹' F
    let B := whiteBox J T 0 ε
    let D := P.real (M ∩ finiteGrid J T 0)-P.real ((M ∩ freeGrid J T) ∩ B)/P.real B
    0 ≤ D ∧ D ≤ pinMass P J T 0-pinMass P J T (-ε) :=
  pin_gap_of_joint_factor (mF.preimage (Measurable.of_eval (fun i => eval_meas J (u i)))) ht e p
    (fun d => raw_pin_factor law T d 0 ε u hu mF)
#print axioms raw_pin_factor
#print axioms raw_pin_cost
end KiwiLean.R007.Gaussian
