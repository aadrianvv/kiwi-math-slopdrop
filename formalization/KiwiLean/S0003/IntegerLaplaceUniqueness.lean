import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace KiwiLean.S0003
open Set Filter MeasureTheory Real
open scoped Topology Polynomial
noncomputable section

/-- Integer-positive Laplace moments determine every continuous test of the
compact coordinate u=e^{−t}. This avoids changing variables at infinity and
works for the original weighted time measure. -/
theorem continuous_test_from_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g u : Ω→ℝ} (hg : Integrable g μ) (hu : Measurable u)
    (hr : ∀ᵐ x ∂μ,u x∈Icc (0:ℝ) 1)
    (hm : ∀ k : ℕ, ∫ x,g x*(u x)^k ∂μ=0)
    {ψ : ℝ→ℝ} (hψ : Continuous ψ) (hψI : Integrable (fun x=>g x*ψ (u x)) μ) :
    ∫ x,g x*ψ (u x) ∂μ=0 := by
  have hpow (k : ℕ) : Integrable (fun x=>g x*(u x)^k) μ := by
    apply Integrable.mono hg (hg.aestronglyMeasurable.mul (hu.pow_const k).aestronglyMeasurable)
    filter_upwards [hr] with x hx
    change ‖g x * u x ^ k‖ ≤ ‖g x‖
    rw [norm_mul,Real.norm_eq_abs (u x ^ k),abs_of_nonneg (pow_nonneg hx.1 k)]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2 : u x ^ k≤1) (norm_nonneg (g x))
  have hpol (p : ℝ[X]) : Integrable (fun x=>g x*p.eval (u x)) μ ∧ ∫ x,g x*p.eval (u x) ∂μ=0 := by
    have E : (fun x=>g x*p.eval (u x)) = fun x=>∑ k ∈ Finset.range (p.natDegree+1),p.coeff k*(g x*(u x)^k) := by
      funext x
      rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hterm (k : ℕ) : Integrable (fun x=>p.coeff k*(g x*(u x)^k)) μ := (hpow k).const_mul _
    rw [E]
    constructor
    · exact integrable_finsetSum _ (fun k _=>hterm k)
    · rw [integral_finsetSum _ (fun k _=>hterm k)]
      apply Finset.sum_eq_zero
      intro k hk
      rw [integral_const_mul,hm k,mul_zero]
  let C := ∫ x,‖g x‖ ∂μ
  have C0 : 0≤C := integral_nonneg (fun _=>norm_nonneg _)
  let J := ∫ x,g x*ψ (u x) ∂μ
  by_contra hn
  have jpos : 0 < |J| := abs_pos.mpr (show J≠0 from hn)
  let ε := |J| /(2*(C+1))
  have ep : 0<ε := div_pos jpos (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn ε ep
  have hdiff := hψI.sub (hpol p).1
  have hbound : ∀ᵐ x ∂μ, ‖g x*ψ (u x)-g x*p.eval (u x)‖≤ε*‖g x‖ := by
    filter_upwards [hr] with x hx
    rw [←mul_sub,norm_mul,Real.norm_eq_abs (ψ (u x)-p.eval (u x)),abs_sub_comm,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hp _ hx).le (norm_nonneg _)
  have hineq := integral_mono_ae hdiff.norm (hg.norm.const_mul ε) hbound
  have L := norm_integral_le_integral_norm (fun x=>g x*ψ (u x)-g x*p.eval (u x)) (μ:=μ)
  rw [integral_sub hψI (hpol p).1,(hpol p).2,sub_zero] at L
  rw [integral_const_mul] at hineq
  have K : |J|≤ε*C := by simpa [C,J,Real.norm_eq_abs] using L.trans hineq
  have e : ε*(2*(C+1))=|J| := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_pos ep (show 0<C+2 by linarith)]

/-- A bounded continuous scalar read on nonnegative time is uniquely
identified by its positive integer Laplace moments. The test ψ below is
continuous even at 0 because the extra factor y damps the log-inverse. -/
theorem bounded_continuous_integer_laplace_unique {f : ℝ→ℝ} (hf : Continuous f)
    {B : ℝ} (hB : 0≤B) (hb : ∀ t,‖f t‖≤B)
    (hm : ∀ k : ℕ, ∫ t in Ici (0:ℝ), (exp (-t)*f t)*(exp (-t))^k=0) :
    ∀ t≥0,f t=0 := by
  let ν := volume.restrict (Ici (0:ℝ))
  let g := fun t:ℝ=>exp (-t)*f t
  let u := fun t:ℝ=>exp (-t)
  have hg : Integrable g ν := by
    have h : IntegrableOn (fun t:ℝ => exp (-t)) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (by
      simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi 0 (b:=1) zero_lt_one)
    have hb' : Integrable (fun t:ℝ=>B*exp (-t)) ν := h.const_mul _
    apply Integrable.mono' hb' ((continuous_exp.comp continuous_neg).mul hf).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    change ‖exp (-t)*f t‖≤B*exp (-t)
    rw [norm_mul,Real.norm_eq_abs (exp (-t)),abs_of_pos (exp_pos _),mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le
  have hu : Measurable u := (continuous_exp.comp continuous_neg).measurable
  have hr : ∀ᵐ t ∂ν, u t∈Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  let ψ := fun y:ℝ=>y*f (-log y)
  have hψ : Continuous ψ := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hz : y=0
    · subst y
      have H : Tendsto (fun y:ℝ=>B*|y|) (𝓝 0) (𝓝 0) := by
        have hC : Continuous (fun y:ℝ=>B*|y|) := continuous_const.mul continuous_abs
        simpa using (hC.continuousAt (x:=(0:ℝ))).tendsto
      change Tendsto ψ (𝓝 0) (𝓝 (ψ 0))
      rw [show ψ 0=0 by simp [ψ]]
      apply squeeze_zero_norm (fun y=>?_ ) H
      unfold ψ
      rw [norm_mul,Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb (-log y)) (abs_nonneg y)
    · exact continuousAt_id.mul (hf.continuousAt.comp (continuousAt_log hz).neg)
  have hψu (t:ℝ) : ψ (u t)=exp (-t)*f t := by simp [ψ,u,log_exp]
  have hψI : Integrable (fun t=>g t*ψ (u t)) ν := by
    apply Integrable.mono' (hg.norm.const_mul B) (hg.aestronglyMeasurable.mul ((hψ.measurable.comp hu).aestronglyMeasurable))
    filter_upwards [hr] with t ht
    change ‖g t*ψ (u t)‖≤B*‖g t‖
    have hp : ‖ψ (u t)‖≤B := by
      rw [hψu,norm_mul,Real.norm_eq_abs (exp (-t)),abs_of_pos (exp_pos _)]
      calc
        _ ≤ exp (-t)*B := mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le
        _ ≤ B := by simpa [u] using mul_le_mul_of_nonneg_right ht.2 hB
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have J := continuous_test_from_moments ν hg hu hr hm hψ hψI
  have Eq : (fun t=>g t*ψ (u t))=(fun t=>g t^2) := by
    funext t
    rw [hψu,pow_two]
  rw [Eq] at J hψI
  have H := (integral_eq_zero_iff_of_nonneg (fun t=>sq_nonneg (g t)) hψI).mp J
  have hcont : Continuous (fun t=>g t^2) := ((continuous_exp.comp continuous_neg).mul hf).pow 2
  have he : EqOn (fun t=>g t^2) 0 (Ici (0:ℝ)) := by
    apply MeasureTheory.Measure.eqOn_of_ae_eq (μ:=volume) H hcont.continuousOn continuousOn_const
    simp [closure_Ioi]
  intro t ht
  have z : g t^2=0 := he ht
  have hz : g t=0 := sq_eq_zero_iff.mp z
  change exp (-t)*f t=0 at hz
  exact (mul_eq_zero.mp hz).resolve_left (exp_pos _).ne'

#print axioms continuous_test_from_moments
#print axioms bounded_continuous_integer_laplace_unique
end
end KiwiLean.S0003
