import KiwiLean.S0012.AmbientDimension
import KiwiLean.S0012.GenerationMean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Passing from each fixed strict cover exponent to the exact almost-sure
Hausdorff bound log m, by a countable sequence of exponents. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

/-- The ambient actual GW boundary dimension is at most log m almost
surely. The endpoint is not merely every fixed greater exponent separately. -/
theorem ae_dim_boundary_exact (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (m : ℝ) (hm : 1<m) (hmean : offspringMean ν=ENNReal.ofReal m) :
    ∀ᵐ T ∂gw ν, dimH (treeBoundary T)≤ENNReal.ofReal (Real.log m) := by
  have mp : 0<m := zero_lt_one.trans hm
  have lm : 0<Real.log m := Real.log_pos hm
  let d (n : ℕ) : ℝ≥0 := ⟨Real.log m+1/((n:ℝ)+1),by positivity⟩
  have cut (n : ℕ) : ENNReal.ofReal m*ENNReal.ofReal (Real.exp (-(d n:ℝ)))<1 := by
    rw [←ENNReal.ofReal_mul mp.le,←ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr
    have H : m*Real.exp (-(d n:ℝ))=Real.exp (-(1/((n:ℝ)+1))) := by
      rw [←Real.exp_log mp,←Real.exp_add]
      congr 1
      change Real.log m - (Real.log m + 1 / ((n:ℝ)+1)) = _
      ring
    rw [H]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have h (n : ℕ) : ∀ᵐ T ∂gw ν, dimH (treeBoundary T)≤d n := ae_dim_boundary_of_mean (gw ν) (ENNReal.ofReal m) (d n) (cut n)
    (fun k => by rw [generation_expected ν k,hmean])
  have ht : Tendsto (fun n => (d n:ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal (Real.log m))) := by
    have H : Tendsto (fun n : ℕ=>Real.log m+1/((n:ℝ)+1)) atTop (𝓝 (Real.log m)) := by
      have H0 := (tendsto_const_nhds (x := Real.log m) : Tendsto (fun _ : ℕ => Real.log m) atTop (𝓝 (Real.log m))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using H0
    have E (n : ℕ) : (d n:ℝ≥0∞)=ENNReal.ofReal (Real.log m+1/((n:ℝ)+1)) := by
      exact (ENNReal.ofReal_coe_nnreal (p:=d n)).symm
    simpa only [E] using ENNReal.tendsto_ofReal H
  filter_upwards [ae_all_iff.2 h] with T hT
  exact ge_of_tendsto' ht hT

#print axioms ae_dim_boundary_exact
end
end KiwiLean.S0012
