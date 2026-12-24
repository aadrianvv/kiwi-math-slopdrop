import KiwiLean.S0005.PathLaw
import KiwiLean.S0005.Rescaled
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact scaling of occupation moments -/
noncomputable section
namespace KiwiLean.S0005
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

theorem Mode.H_dilate (a : Mode) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    a.H ((Real.sqrt t:ℂ) * z) = (t:ℂ) ^ a.p * a.H z := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  simp only [H,harmonic,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr ht),Complex.ofReal_mul,mul_div_mul_left _ _ hn,mul_pow]
  rw [pow_mul,← Complex.ofReal_pow,Real.sq_sqrt ht.le,mul_assoc]

private theorem H_rescaled (a : Mode) {t : ℝ} (ht : 0 < t) (s : ℝ) (ω : Ω) :
    a.H (W (t*s) ω) = (t:ℂ)^a.p * a.H (rescaled W t s ω) := by
  rw [← a.H_dilate ht,rescaled,mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne')]

private theorem U_rescaled (a : Mode) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    (Observations.atTime W t).U a ω =
      (t:ℂ)^(a.p+1) * (Observations.path (rescaled W t)).U a ω := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=1) (fun s => a.H (W s ω)) t
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ht.le,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,Complex.real_smul] at he
  change (∫ s in Icc (0:ℝ) t, a.H (W s ω)) = _
  rw [← he]
  simp_rw [H_rescaled a ht,integral_const_mul]
  rw [pow_succ]
  unfold Observations.path
  ring

theorem raw_rescaled (a : Mode) (I : List Mode) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    (Observations.atTime W t).raw a I ω =
      (t:ℂ) ^ a.deg I * (Observations.path (rescaled W t)).raw a I ω := by
  induction I with
  | nil =>
    have he := H_rescaled (W:=W) a ht 1 ω
    rw [mul_one] at he
    simpa [Observations.raw,Observations.A,Observations.atTime,Observations.path,Mode.deg] using he
  | cons i I ih =>
    have hr (o : Observations Ω) : o.raw a (i :: I) ω = o.U i ω * o.raw a I ω := by
      simp only [Observations.raw,List.map_cons,List.prod_cons]
      ring
    have hd : a.deg (i :: I) = (i.p+1) + a.deg I := by
      simp only [Mode.deg,List.map_cons,List.sum_cons]
      omega
    rw [hr,hr,ih,U_rescaled i ht,hd,pow_add]
    ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem raw_integral_path (h : Brownian μ W) (a : Mode) (I : List Mode) :
    (∫ ω, (Observations.path W).raw a I ω ∂μ) =
      ∫ p, rawPath 1 a I p ∂μ.map (history W 1) := by
  rw [integral_map (h.history_meas 1).aemeasurable (rawPath_meas 1 a I).aestronglyMeasurable]
  exact integral_congr_ae (h.rawPath_history ⟨zero_le_one,le_rfl⟩ a I).symm

theorem Brownian.scale [IsProbabilityMeasure μ] (h : Brownian μ W) (a : Mode) (I : List Mode)
    (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) :
    (∫ ω, (Observations.atTime W t).raw a I ω ∂μ) =
      (t:ℂ) ^ a.deg I * ∫ ω, (Observations.path W).raw a I ω ∂μ := by
  have hk := h.rescale ht h1
  simp_rw [raw_rescaled a I ht]
  rw [integral_const_mul,raw_integral_path hk,raw_integral_path h,hk.path_law h]

#print axioms Brownian.scale
end KiwiLean.S0005
