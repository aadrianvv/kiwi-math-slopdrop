import KiwiLean.R007.PinBoxes
import KiwiLean.R007.CoupledReference
/-! The exact independent exterior-pair box mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal
def independentPinMass (a b : ℝ) : ℝ := ((gaussianReal 0 (1/2)).real (Icc a b))^2
theorem independentPinMass_pos {a b : ℝ} (h : a < b) : 0 < independentPinMass a b := by
  let : (gaussianReal 0 (1/2)).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1/2 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have p := isOpen_Ioo.measure_pos (gaussianReal 0 (1/2)) (nonempty_Ioo.mpr h)
  exact pow_pos (ENNReal.toReal_pos (p.trans_le (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)) _
theorem white_box_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    P.real (whiteBox J t a b) = independentPinMass a b := by
  have h := (endpoints_independent law ht).measure_inter_preimage_eq_mul (Icc a b) (Icc a b) measurableSet_Icc measurableSet_Icc
  have e : whiteBox J t a b = ((J beginNoise) ⁻¹' Icc a b) ∩ ((J (endNoise t)) ⁻¹' Icc a b) := by
    ext x;exact ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i;exact h.1;exact h.2⟩
  rw [measureReal_def,e,h,ENNReal.toReal_mul,independentPinMass,pow_two]
  exact congrArg₂ (·*·) ((exterior_law law t false).measureReal_eq measurableSet_Icc)
    ((exterior_law law t true).measureReal_eq measurableSet_Icc)

#print axioms white_box_mass
end KiwiLean.R007.Gaussian
