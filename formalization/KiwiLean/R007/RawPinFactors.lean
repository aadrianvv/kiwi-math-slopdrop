import KiwiLean.R007.PinBoxes
import KiwiLean.R007.WhiteCutSupport
/-! Arbitrary measurable marks of the whole RAW interior sheet, not merely of
the position process, factor independently of the two artificial exterior pins.
The resulting additive pin error is uniform over all such marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

omit [IsProbabilityMeasure P] in
theorem raw_soft_pin_factor {ι κ : Type} [Countable κ] (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T a b : ℝ) (t k : κ → ℝ) (u : ι → Driving) (hu : ∀ i, sheetSupported (Ioc 0 T) (u i))
    {F : Set (ι → ℝ)} (mF : MeasurableSet F) :
    let M := (fun w i => J (u i) w) ⁻¹' F
    P.real ((M ∩ {w | ∀ i, J (interior T (t i)) w ≤ k i}) ∩ whiteBox J T a b) =
      P.real (M ∩ {w | ∀ i, J (interior T (t i)) w ≤ k i}) * P.real (whiteBox J T a b) := by
  let v : ι ⊕ κ → Driving := Sum.elim u (fun q => interior T (t q))
  have ortho (i : ι ⊕ κ) (j : Bool) : ⟪v i,exterior T j⟫=0 := by
    cases i with
    | inr i => exact interior_exterior _ _ _
    | inl i =>
      cases j with
      | false =>
        apply disjoint_sheet_inner (hu i) (restricted_support (Iic 0) measurableSet_Iic 0)
        exact Set.disjoint_left.mpr fun _ x y=>x.1.not_ge y
      | true => exact disjoint_sheet_inner (hu i) (restricted_support _ measurableSet_Ioi T) Ioc_disjoint_Ioi_same
  let V := {z : (ι ⊕ κ)→ℝ | (fun i => z (.inl i)) ∈ F ∧ ∀ q : κ, z (.inr q) ≤ k q}
  let W := {y : Bool → ℝ | ∀ i, y i ∈ Icc a b}
  have mV : MeasurableSet V := by
    refine (mF.preimage (Measurable.of_eval (fun i => measurable_pi_apply (X:=fun _:ι⊕κ => ℝ) (Sum.inl i : ι⊕κ)))).inter ?_
    change MeasurableSet {z : (ι ⊕ κ)→ℝ | ∀ q : κ, z (.inr q) ≤ k q}
    simp only [ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mW : MeasurableSet W := by
    simp only [W,ofPred_forall];exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((eval_indep law v (exterior T) ortho).measure_inter_preimage_eq_mul V W mV mW)
  rw [ENNReal.toReal_mul] at H
  exact H

#print axioms raw_soft_pin_factor
end KiwiLean.R007.Gaussian
