import KiwiLean.S0012.SpineL2Identity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Strictly positive GW weights give a genuine Laplace transform
strictly between zero and one, without a lower deterministic bound on W. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
theorem positive_weight_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (w : Ω→ℝ) (hw : Measurable w)
    (hwp : ∀ᵐ T ∂P,0<w T) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧
      (∫⁻ T,ENNReal.ofReal (Real.exp (-w T)) ∂P)=ENNReal.ofReal r := by
  let f (T : Ω) := Real.exp (-w T)
  have hf : Measurable f := hw.neg.exp
  have hf_lt : ∀ᵐ T ∂P,f T<1 := hwp.mono fun T hT=>Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hI : Integrable f P := by
    refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hf_lt] with T ht
    simpa [f,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht.le
  let r := ∫ T,f T ∂P
  have hr : 0<r := integral_exp_pos hI
  have Hd : 0<∫ T,1-f T ∂P := by
    have H : ∀ᵐ T ∂P,0<1-f T := hf_lt.mono fun _ h=>sub_pos.mpr h
    have H0 : 0 ≤ᵐ[P] (fun T=>1-f T) := H.mono fun _ h=>h.le
    have hId : Integrable (fun T=>1-f T) P := (integrable_const 1).sub hI
    refine lt_of_le_of_ne (integral_nonneg_of_ae H0) ?_
    intro he
    have Hzero := (integral_eq_zero_iff_of_nonneg_ae H0 hId).mp he.symm
    have Hfalse : ∀ᵐ T ∂P, False := by
      filter_upwards [H,Hzero] with T ht hz
      exact ht.ne' hz
    exact (NeZero.ne P) (by simpa using Hfalse)
  have hr' : r<1 := by rw [integral_sub (integrable_const 1) hI,integral_const] at Hd; simpa [r] using Hd
  refine ⟨r,hr,hr',?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>(Real.exp_pos _).le)).symm

#print axioms positive_weight_laplace
end
end KiwiLean.S0012
