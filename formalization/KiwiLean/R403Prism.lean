import KiwiLean.R403Sweep
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# R403 §6: physical volumes of the two opposing prisms

The same kernel chart and the same transversal axis are used for both
supporting sections. A single (possibly non-Euclidean) Haar conversion
factor therefore suffices for both volumes.
-/

set_option autoImplicit false
open MeasureTheory Set Module
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403.SweepDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (D : SweepDirection K)

private def join : D.f.ker × ℝ →ₗ[ℝ] E where
  toFun z := (z.1 : E) + z.2 • D.axis
  map_add' := by
    rintro ⟨x,r⟩ ⟨y,s⟩
    change ((x:E)+y) + (r+s) • D.axis = _
    rw [add_smul]
    change _ = (x:E) + r • D.axis + ((y:E) + s • D.axis)
    abel
  map_smul' := by
    rintro a ⟨x,r⟩
    change a • (x:E) + (a*r) • D.axis = a • ((x:E) + r • D.axis)
    rw [smul_add,mul_smul]

private theorem join_bijective : Function.Bijective D.join := by
  constructor
  · rintro ⟨x,r⟩ ⟨y,s⟩ h
    change (x:E) + r • D.axis = (y:E) + s • D.axis at h
    have hh := congrArg D.f h
    have hx : D.f x = 0 := x.property
    have hy : D.f y = 0 := y.property
    rw [map_add,map_add,hx,hy,map_smul,map_smul,D.axis_value,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one,zero_add,zero_add] at hh
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro z
    have h : z - D.f z • D.axis ∈ D.f.ker := by
      change D.f (z - D.f z • D.axis) = 0
      rw [map_sub,map_smul,D.axis_value,smul_eq_mul,mul_one,sub_self]
    exact ⟨(⟨_,h⟩,D.f z),sub_add_cancel _ _⟩

variable [FiniteDimensional ℝ E]

def chart : (D.f.ker × ℝ) ≃L[ℝ] E :=
  (LinearEquiv.ofBijective D.join D.join_bijective).toContinuousLinearEquiv

def prism (p : E) (B : Set D.f.ker) (I : Set ℝ) : Set E :=
  {z | D.chart.symm (z-p) ∈ B ×ˢ I}

theorem mem_prism {p z : E} {B : Set D.f.ker} {I : Set ℝ} :
    z ∈ D.prism p B I ↔ ∃ v ∈ B, ∃ s ∈ I, z = p + (v:E) + s • D.axis := by
  constructor
  · intro hz
    let a := D.chart.symm (z-p)
    have ha : a ∈ B ×ˢ I := hz
    refine ⟨a.1,ha.1,a.2,ha.2,?_⟩
    have he : (a.1:E) + a.2 • D.axis = z-p := D.chart.apply_symm_apply _
    rw [add_assoc,he,add_sub_cancel]
  · rintro ⟨v,hv,s,hs,rfl⟩
    have he : p + (v:E) + s • D.axis - p = D.chart (v,s) := by
      change _ = (v:E) + s • D.axis
      abel
    unfold prism
    rw [mem_ofPred,he,D.chart.symm_apply_apply]
    exact ⟨hv,hs⟩

theorem compact_prism {p : E} {B : Set D.f.ker} {I : Set ℝ} (hb : IsCompact B)
    (hi : IsCompact I) : IsCompact (D.prism p B I) := by
  have he : D.prism p B I = (fun z => p + D.chart z) '' (B ×ˢ I) := by
    ext x
    rw [D.mem_prism]
    constructor
    · rintro ⟨v,hv,s,hs,rfl⟩
      exact ⟨(v,s),⟨hv,hs⟩,(add_assoc _ _ _).symm⟩
    · rintro ⟨⟨v,s⟩,⟨hv,hs⟩,rfl⟩
      exact ⟨v,hv,s,hs,(add_assoc _ _ _).symm⟩
  rw [he]
  exact (hb.prod hi).image (continuous_const.add D.chart.continuous)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def tangentMeasure : Measure D.f.ker := Measure.addHaar

instance : D.tangentMeasure.IsAddHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaar : Measure D.f.ker))

def chartFactor : ℝ := ((μ.map D.chart.symm).addHaarScalarFactor
  (D.tangentMeasure.prod volume) : ℝ)

theorem measurable_prism {p : E} {B : Set D.f.ker} {I : Set ℝ}
    (hb : MeasurableSet B) (hi : MeasurableSet I) : MeasurableSet (D.prism p B I) :=
  (hb.prod hi).preimage (D.chart.symm.continuous.comp (continuous_id.sub continuous_const)).measurable

/-- Volume is base mass times interval length, up to one common constant. -/
theorem real_prism (p : E) {B : Set D.f.ker} {I : Set ℝ}
    (hb : MeasurableSet B) (hi : MeasurableSet I) :
    μ.real (D.prism p B I) = D.chartFactor μ * D.tangentMeasure.real B * volume.real I := by
  have he : D.prism p B I = (fun z => z + -p) ⁻¹' (D.chart.symm ⁻¹' (B ×ˢ I)) := by
    ext z
    simp [prism,sub_eq_add_neg]
  have h := Measure.isAddLeftInvariant_eq_smul (μ.map D.chart.symm)
    (D.tangentMeasure.prod volume)
  rw [Measure.real_def,he,measure_preimage_add_right,
    ← Measure.map_apply D.chart.symm.continuous.measurable (hb.prod hi),h,
    Measure.smul_apply,Measure.prod_prod]
  change ((↑((μ.map D.chart.symm).addHaarScalarFactor (D.tangentMeasure.prod volume)) :
    ℝ≥0∞) * _).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc]
  rfl

end KiwiLean.R403.SweepDirection
