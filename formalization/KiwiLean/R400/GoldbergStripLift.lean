module

public import KiwiLean.R400.ThetaLambdaCovering
public import KiwiLean.R400.StripChart
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Lift the actual Goldberg source strip through the two templates

The two template maps are actual surjective coverings of the punctured
plane. The w-strip is convex, hence contractible. Its continuous maps
into the punctured plane lift without further topological inputs; the
matching deck endpoint of a single vertical path forces the global
vertical shift. Identifying that endpoint from the manuscript's marked
word is a separate problem.
-/

namespace KiwiLean.R400.GoldbergStripLift

open Set Function UpperHalfPlane
open scoped Topology
open JacobiProduct ThetaLambdaLaw ThetaLambdaCovering
open LambdaFiniteSymmetries LambdaCompactReduction
open IntervalReplay SampleD StripDeckPeriod StripChart ModularLogDerivative
noncomputable section

def targetRotateValue (z : ℂ) : ℂ := (z - 1) / z
def targetRotateBackValue (z : ℂ) : ℂ := 1 / (1 - z)

theorem targetRotate_avoids (z : PuncturedPlane) :
    targetRotateValue z ≠ 0 ∧ targetRotateValue z ≠ 1 := by
  change ((z : ℂ) - 1) / (z : ℂ) ≠ 0 ∧ ((z : ℂ) - 1) / (z : ℂ) ≠ 1
  refine ⟨div_ne_zero (sub_ne_zero.mpr z.2.2) z.2.1, fun h => ?_⟩
  have e := (div_eq_iff z.2.1).mp h
  have impossible : (1 : ℂ) = 0 := by linear_combination -e
  exact one_ne_zero impossible

theorem targetBack_avoids (z : PuncturedPlane) :
    targetRotateBackValue z ≠ 0 ∧ targetRotateBackValue z ≠ 1 := by
  have den : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm z.2.2)
  change (1 : ℂ) / (1 - z) ≠ 0 ∧ (1 : ℂ) / (1 - z) ≠ 1
  refine ⟨div_ne_zero one_ne_zero den, fun h => z.2.1 ?_⟩
  have e := (div_eq_iff den).mp h
  linear_combination e

theorem targetBack_rotate {z : ℂ} (hz : z ≠ 0) :
    targetRotateBackValue (targetRotateValue z) = z := by
  unfold targetRotateBackValue targetRotateValue
  have denom : 1 - (z - 1) / z = 1 / z := by field_simp [hz]; ring
  rw [denom, one_div_div, div_one]

theorem targetRotate_back {z : ℂ} (hz : z ≠ 1) :
    targetRotateValue (targetRotateBackValue z) = z := by
  unfold targetRotateBackValue targetRotateValue
  have den := sub_ne_zero.mpr (Ne.symm hz)
  field_simp [den]
  ring

/-- The second case's punctured-plane coordinate change. -/
def targetRotate : PuncturedPlane ≃ₜ PuncturedPlane where
  toFun z := ⟨targetRotateValue z, targetRotate_avoids z⟩
  invFun z := ⟨targetRotateBackValue z, targetBack_avoids z⟩
  left_inv z := Subtype.ext (targetBack_rotate z.2.1)
  right_inv z := Subtype.ext (targetRotate_back z.2.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div continuous_subtype_val
      (fun z => z.2.1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.div (continuous_const.sub continuous_subtype_val)
      (fun z => sub_ne_zero.mpr (Ne.symm z.2.2))

def targetTemplate (t : ℕ) : PuncturedPlane ≃ₜ PuncturedPlane :=
  if t = 1 then Homeomorph.refl _ else targetRotate

def templateMap (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5) :
    sourceStrip ell → PuncturedPlane :=
  targetTemplate t ∘ lambdaMap ∘ stripHomeomorphUpper t ellNonneg ellValue

theorem templateMap_coe (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (v : sourceStrip ell) :
    (templateMap t ellNonneg ellValue v : ℂ) =
      modularG t thetaLambda (exactAlpha t ell) v := by
  by_cases ht : t = 1
  · simp [templateMap, targetTemplate, ht, lambdaMap, upperLambda, stripHomeomorphUpper, modularG]
  · simp [templateMap, targetTemplate, ht, lambdaMap, upperLambda, stripHomeomorphUpper, modularG,
      targetRotate, targetRotateValue]

theorem templateMap_covering (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) : IsCoveringMap (templateMap t ellNonneg ellValue) :=
  (lambdaMap_isCoveringMap.comp_homeomorph (stripHomeomorphUpper t ellNonneg ellValue))
    |>.homeomorph_comp (targetTemplate t)

theorem templateMap_surjective (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) : Surjective (templateMap t ellNonneg ellValue) :=
  (targetTemplate t).surjective.comp
    (lambdaMap_surjective.comp (stripHomeomorphUpper t ellNonneg ellValue).surjective)

def wStrip (a : ℝ) : Set ℂ := {w | |w.re| < a}

theorem wStrip_open (a : ℝ) : IsOpen (wStrip a) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

theorem wStrip_convex (a : ℝ) : Convex ℝ (wStrip a) := by
  have eq : wStrip a = {w : ℂ | -a < w.re} ∩ {w : ℂ | w.re < a} := by
    ext w
    change |w.re| < a ↔ -a < w.re ∧ w.re < a
    exact abs_lt
  rw [eq]
  exact (convex_halfSpace_re_gt (-a)).inter (convex_halfSpace_re_lt a)

theorem wStrip_zero {a : ℝ} (ha : 0 < a) : (0 : ℂ) ∈ wStrip a := by
  simpa [wStrip] using ha

theorem wStrip_vertical {a : ℝ} {w : ℂ} (hw : w ∈ wStrip a) :
    w + verticalStep ∈ wStrip a := by
  change |(w + verticalStep).re| < a
  change |w.re| < a at hw
  simpa [verticalStep, Complex.add_re, Complex.mul_re] using hw

def shiftW (a : ℝ) (w : wStrip a) : wStrip a := ⟨w + verticalStep, wStrip_vertical w.2⟩
def shiftV (ell : ℝ) (v : sourceStrip ell) : sourceStrip ell :=
  ⟨v + verticalStep, sourceStrip_vertical v.2⟩

theorem shiftW_continuous (a : ℝ) : Continuous (shiftW a) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem shiftV_continuous (ell : ℝ) : Continuous (shiftV ell) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem templateMap_shift (t : ℕ) {ell : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) :
    templateMap t ellNonneg ellValue ∘ shiftV ell = templateMap t ellNonneg ellValue := by
  funext v
  apply Subtype.ext
  change (templateMap t ellNonneg ellValue (shiftV ell v) : ℂ) =
    (templateMap t ellNonneg ellValue v : ℂ)
  rw [templateMap_coe, templateMap_coe]
  exact modularG_vertical t ellNonneg ellValue v.2

/-- Actual based lifting for either of the two template maps, over
any nonempty source strip. -/
theorem existsUnique_templateLift (t : ℕ) {ell a : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (ha : 0 < a) (f : C(wStrip a, PuncturedPlane))
    (w₀ : wStrip a) (v₀ : sourceStrip ell) (base : templateMap t ellNonneg ellValue v₀ = f w₀) :
    ∃! φ : C(wStrip a, sourceStrip ell), φ w₀ = v₀ ∧ templateMap t ellNonneg ellValue ∘ φ = f := by
  let _ : ContractibleSpace (wStrip a) := (wStrip_convex a).contractibleSpace ⟨0, wStrip_zero ha⟩
  let _ : LocallyPathConnectedSpace (wStrip a) :=
    (wStrip_open a).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  exact (templateMap_covering t ellNonneg ellValue).existsUnique_continuousMap_lifts f w₀ v₀ base

theorem templateLift_shift_of_endpoint (t : ℕ) {ell a : ℝ} (ellNonneg : 0 ≤ ell)
    (ellValue : Real.cosh ell = 5) (ha : 0 < a)
    (f : C(wStrip a, PuncturedPlane)) (φ : C(wStrip a, sourceStrip ell))
    (lift : templateMap t ellNonneg ellValue ∘ φ = f) (period : (f : wStrip a → _) ∘ shiftW a = f)
    (w₀ : wStrip a) (endpoint : φ (shiftW a w₀) = shiftV ell (φ w₀)) :
    (φ : wStrip a → _) ∘ shiftW a = shiftV ell ∘ φ := by
  let _ : ContractibleSpace (wStrip a) := (wStrip_convex a).contractibleSpace ⟨0, wStrip_zero ha⟩
  apply (templateMap_covering t ellNonneg ellValue).eq_of_comp_eq
    (φ.continuous.comp (shiftW_continuous a)) ((shiftV_continuous ell).comp φ.continuous) _ w₀ endpoint
  rw [← Function.comp_assoc, lift, period, ← Function.comp_assoc, templateMap_shift, lift]

end
end KiwiLean.R400.GoldbergStripLift
