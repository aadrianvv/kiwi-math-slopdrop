import KiwiLean.R007.ExactTemperatureRounding
import Mathlib.Probability.Moments.Basic

/-! A variance-sensitive finite-array Chernoff bound. The caller
keeps the minimum between the universal floor bound and the much
smaller common-temperature perturbation in each actual coordinate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

theorem exp_quad {z:ℝ} (h:|z|≤1) : exp z ≤ 1+z+z^2 := by
  have H := Real.exp_bound h (by decide : 0<2)
  norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at H
  linarith only [(abs_le.mp H).2,sq_nonneg z]

theorem bounded_mgf {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {f:Ω→ℝ} (mf:Measurable f) (p:∀ᵐx ∂μ,|f x|≤4)
    (mz:(∫x,f x ∂μ)=0) {v:ℝ} (mv:(∫x,f x^2 ∂μ)≤v) {t:ℝ} (ht:|t|≤1/4) :
    Integrable (fun x=>exp (t*f x)) μ ∧ mgf f μ t≤ exp (t^2*v) := by
  have L := memLp_of_bounded (p.mono fun _ hx=>abs_le.mp hx) mf.aestronglyMeasurable 2
  have I := L.integrable (by norm_num)
  have S := L.integrable_sq
  have B : ∀ᵐ x ∂μ,|t*f x|≤1 := p.mono (fun _ hx=>by
    rw [abs_mul]
    exact (mul_le_mul ht hx (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have E:Integrable (fun x=>exp (t*f x)) μ := (integrable_const (exp 1)).mono'
    (mf.const_mul t).exp.aestronglyMeasurable (B.mono fun _ h=>by
      rw [Real.norm_of_nonneg (exp_pos _).le];exact exp_le_exp.mpr ((le_abs_self _).trans h))
  have J : Integrable (fun x=>1+t*f x) μ := (integrable_const (1:ℝ)).add (I.const_mul _)
  have K : Integrable (fun x=>t^2*(f x)^2) μ := S.const_mul _
  have P : (∫x,exp (t*f x) ∂μ) ≤ ∫x,(1+t*f x)+t^2*(f x)^2 ∂μ := by
    apply integral_mono_ae E (show Integrable (fun x=>(1+t*f x)+t^2*(f x)^2) μ from J.add K)
    filter_upwards [B] with x hx
    simpa only [mul_pow] using exp_quad hx
  rw [integral_add J K,integral_add (integrable_const (1:ℝ)) (I.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,mz,mul_zero,add_zero] at P
  refine ⟨E,?_⟩
  calc mgf f μ t ≤ 1+t^2*(∫x,f x^2 ∂μ) := P
       _ ≤ 1+t^2*v := by gcongr
       _ ≤ exp (t^2*v) := by linarith only [add_one_le_exp (t^2*v)]

theorem finite_upper_price {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {d:ℕ} (X:Fin d→Ω→ℝ) (v:Fin d→ℝ) (mf:∀i,Measurable (X i)) (ind:iIndepFun X μ)
    (hp:∀i,∀ᵐx ∂μ,|X i x|≤4) (m:∀i,(∫z,X i z ∂μ)=0)
    (s:∀i,(∫z,(X i z)^2 ∂μ)≤v i) {t:ℝ} (pos:0≤t) (bound:t≤1/4) (u:ℝ) :
    μ.real {z|u≤∑i:Fin d,X i z} ≤ exp (-t*u+t^2*∑i,v i) := by
  have ht:|t|≤1/4:=by simpa [abs_of_nonneg pos] using bound
  have H (i:Fin d) := bounded_mgf (mf i) (hp i) (m i) (s i) ht
  have I := ind.integrable_exp_mul_sum mf (s:=univ) (fun i _=>(H i).1)
  have A := measure_ge_le_exp_mul_mgf (X:=∑i:Fin d,X i) u pos I
  simp only [Finset.sum_apply] at A
  calc μ.real {z|u≤∑i:Fin d,X i z} ≤ exp (-t*u)*mgf (∑i:Fin d,X i) μ t :=by
          simpa only [Finset.sum_apply] using A
       _ = exp (-t*u)*∏i,mgf (X i) μ t :=by rw [ind.mgf_sum mf univ]
       _ ≤ exp (-t*u)*∏i,exp (t^2*v i) := mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun i _=>integral_nonneg (fun _=>(exp_pos _).le)) (fun i _=>(H i).2)) (exp_pos _).le
       _ = _ := by rw [←Real.exp_sum,←Finset.mul_sum,←exp_add]

#print axioms finite_upper_price
end KiwiLean.R007.BlockFourier.Temperature

