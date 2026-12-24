import KiwiLean.R007.RoundingConcentration
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! An all-prefix tail from the marginal sub-Gaussian increments.
No independence between the increments is assumed; Jensen before
Markov avoids paying a union bound over the K possible tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

theorem exp_abs_envelope (t x:ℝ) : Real.exp (t*|x|) ≤ Real.exp (t*x)+Real.exp ((-t)*x) := by
  by_cases hx:0≤x
  · rw [abs_of_nonneg hx];exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos (le_of_not_ge hx),mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem prefix_envelope {K k:ℕ} (hK:0<K) (hk:k≤K) (x:ℕ→ℝ) (t:ℝ) (ht:0≤t) :
    Real.exp (t*|∑j∈range k,x j|/K) ≤
      (K:ℝ)⁻¹*∑j∈range K,(Real.exp (t*x j)+Real.exp ((-t)*x j)) := by
  have Kp:0<(K:ℝ):=by exact_mod_cast hK
  have wsum:∑_j∈range K,(K:ℝ)⁻¹=1:=by simp [Kp.ne']
  have J:=convexOn_exp.map_sum_le (w:=fun _:ℕ=>(K:ℝ)⁻¹) (p:=fun j=>t*|x j|)
    (fun _ _=>inv_nonneg.mpr Kp.le) wsum (fun _ _=>Set.mem_univ _)
  simp only [smul_eq_mul,←mul_sum] at J
  have B:|∑j∈range k,x j|≤∑j∈range K,|x j|:=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _=>abs_nonneg _))
  apply (Real.exp_le_exp.mpr (show t*|∑j∈range k,x j|/K≤(K:ℝ)⁻¹*(t*∑j∈range K,|x j|) by
    rw [div_eq_inv_mul];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B ht) (inv_nonneg.mpr Kp.le))).trans
  exact J.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _=>exp_abs_envelope t (x j)) (inv_nonneg.mpr Kp.le))

theorem prefixes_chernoff {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {K:ℕ} (hK:0<K) (X:ℕ→Ω→ℝ) (c:ℕ→NNReal) (v:ℝ)
    (H:∀j∈range K,HasSubgaussianMGF (X j) (c j) μ) (hc:∀j∈range K,(c j:ℝ)≤v)
    (u t:ℝ) (ht:0≤t) :
    μ.real {z | ∃k≤K,u≤|∑j∈range k,X j z|} ≤ 2*Real.exp (v*t^2/2-t*u/K) := by
  have Kp:0<(K:ℝ):=by exact_mod_cast hK
  let G(j:ℕ)(z:Ω):=Real.exp (t*X j z)+Real.exp ((-t)*X j z)
  let F(z:Ω):=(K:ℝ)⁻¹*∑j∈range K,G j z
  have I(j:ℕ)(hj:j∈range K):Integrable (G j) μ:=
    ((H j hj).integrable_exp_mul t).add ((H j hj).integrable_exp_mul (-t))
  have IG(j:ℕ)(hj:j∈range K): (∫z,G j z ∂μ)≤ 2*Real.exp (v*t^2/2) := by
    unfold G
    rw [integral_add ((H j hj).integrable_exp_mul t) ((H j hj).integrable_exp_mul (-t))]
    have A:=(H j hj).mgf_le t; have B:=(H j hj).mgf_le (-t)
    change (∫z,Real.exp (t*X j z) ∂μ)≤_ at A
    change (∫z,Real.exp ((-t)*X j z) ∂μ)≤_ at B
    rw [neg_sq] at B
    have V:Real.exp ((c j:ℝ)*t^2/2) ≤ Real.exp (v*t^2/2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)) (by norm_num))
    linarith [A.trans V,B.trans V]
  have IF:Integrable F μ := (integrable_finsetSum (range K) I).const_mul _
  have M:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ (fun z=>show 0≤F z by dsimp [F,G];positivity)) IF (Real.exp (t*u/K))
  have S : {z | ∃k≤K,u≤|∑j∈range k,X j z|}⊆ {z | Real.exp (t*u/K)≤F z} := by
    rintro z ⟨k,hk,A⟩
    exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left A ht) Kp.le)).trans
      (prefix_envelope hK hk (fun j=>X j z) t ht)
  have B : (∫z,F z ∂μ) ≤ 2*Real.exp (v*t^2/2) := by
    dsimp only [F];rw [integral_const_mul,integral_finsetSum _ I]
    calc
      _ ≤ (K:ℝ)⁻¹*∑_j∈range K,2*Real.exp (v*t^2/2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum IG) (inv_nonneg.mpr Kp.le)
      _ = _ := by simp [Kp.ne',←mul_assoc]
  have V:=((mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) S) (Real.exp_pos _).le).trans M).trans B
  rw [Real.exp_sub,←mul_div_assoc]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr V

#print axioms prefixes_chernoff
end KiwiLean.R007.BlockFourier
