import KiwiLean.P5b.Examples
import KiwiLean.P5b.Prediction
import Mathlib.Probability.Independence.InfinitePi

/-! Concrete, nonvacuous realizations of all three test laws. -/
namespace KiwiLean.P5b
open KiwiLean.P5a MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped ENNReal NNReal
noncomputable section

theorem laplace_probability {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (laplaceLaw b) := by
  let f := fun x : ℝ ↦ b/2 * exp (-b * |x|)
  have hh : (∫ x, f x) = 1 := by
    unfold f
    rw [integral_const_mul,integral_comp_abs (f := fun x ↦ exp (-b * x)),
      integral_exp_mul_Ioi (neg_neg_of_pos hb),mul_zero,exp_zero]
    field_simp
  have hi : Integrable f := Integrable.of_integral_ne_zero (by rw [hh]; exact one_ne_zero)
  have hn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x ↦ by
    change 0 ≤ b/2 * exp (-b * |x|)
    positivity
  refine ⟨?_⟩
  rw [laplaceLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm.trans
    ((congrArg ENNReal.ofReal hh).trans ENNReal.ofReal_one)

def coordinate (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

def model (ν : Measure ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)

theorem model_iid (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IID coordinate (model ν) ∧ (model ν).map (coordinate 0) = ν := by
  have he (i : ℕ) : (model ν).map (coordinate i) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i
  have hm (i : ℕ) : Measurable (coordinate i) := measurable_pi_apply _
  exact ⟨⟨hm,iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id),fun i j ↦ ⟨(hm i).aemeasurable,(hm j).aemeasurable,
      (he i).trans (he j).symm⟩⟩,he 0⟩

theorem three_predictions {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ν : Measure ℝ) (hl : ν = gaussianReal 0 v ∨
      ν = ProbabilityTheory.cond volume (Icc (-a) a) ∨ ν = laplaceLaw b) :
    IsProbabilityMeasure (model ν) ∧ Comparison coordinate (model ν) ∧
    Tendsto (fun n ↦ strictMean coordinate (model ν) n / prediction n) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂model ν, Tendsto (fun n ↦ (strictLis n ω:ℝ) / prediction n) atTop (𝓝 0)) ∧
    TendstoInMeasure (model ν) (fun n ω ↦ (strictLis n ω:ℝ) / prediction n)
      atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure ν := by
    rcases hl with rfl|rfl|rfl
    · infer_instance
    · apply cond_isProbabilityMeasure_of_finite
      · rw [Real.volume_Icc]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      · rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
    · exact laplace_probability hb
  obtain ⟨hi,he⟩ := model_iid ν
  have h : Comparison coordinate (model ν) := by
    rcases hl with rfl|rfl|rfl
    · exact gaussian hi hv he
    · exact uniform hi ha ⟨(hi.meas 0).aemeasurable,he⟩
    · exact laplace hi hb he
  exact ⟨hi.indep.isProbabilityMeasure,h,h.refutation hi⟩

#print axioms laplace_probability
#print axioms three_predictions
end
end KiwiLean.P5b
