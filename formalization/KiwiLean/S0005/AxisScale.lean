import KiwiLean.S0005.AxisObs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! S0005. Exact joint scaling of the Euclidean scalar observables. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {d : ℕ} (e : Space d) {Ω : Type*} {W : ℝ → Ω → Space d}

private theorem rescale_value (t : Test) (a : Mode) {s : ℝ} (hs : 0 < s) (u : ℝ) (ω : Ω) :
    value e t a (W (s*u) ω) = (s:ℂ)^a.p * value e t a (rescaled W s u ω) := by
  rw [←value_dilate e t a hs,rescaled,smul_inv_smul₀ (Real.sqrt_pos.mpr hs).ne']

private theorem rescale_occ (t : Test) (a : Mode) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    (obs e W s).occ t a ω = (s:ℂ)^(a.p+1) * (obs e (rescaled W s) 1).occ t a ω := by
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=1) (fun u => value e t a (W u ω)) s
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs.le,←integral_Icc_eq_integral_Ioc,
    ←integral_Icc_eq_integral_Ioc,Complex.real_smul] at he
  rw [obs_occ,obs_occ,←he,pow_succ]
  simp_rw [rescale_value e t a hs,integral_const_mul]
  ring

theorem rescale_raw (t : Test) (a : Mode) (I : List Factor) {s : ℝ} (hs : 0 < s) (ω : Ω) :
    (obs e W s).raw t a I ω = (s:ℂ) ^ deg a I * (obs e (rescaled W s) 1).raw t a I ω := by
  induction I with
  | nil =>
    have he := rescale_value (W:=W) e t a hs 1 ω
    rw [mul_one] at he
    simpa [Data.raw,obs_endpoint,Jet.prod,deg,mass] using he
  | cons i I ih =>
    have hr (o : Data Ω) : o.raw t a (i :: I) ω = o.occ i.1 i.2 ω * o.raw t a I ω := by
      simp only [Data.raw,Jet.prod,List.map_cons,List.prod_cons]
      ring
    have hd : deg a (i :: I) = (i.2.p+1) + deg a I := by
      simp only [deg,mass,List.map_cons,List.sum_cons]
      omega
    rw [hr,hr,ih,rescale_occ _ _ _ hs,hd,pow_add]
    ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem raw_integral (h : Brownian μ W) (t : Test) (a : Mode) (I : List Factor) :
    (∫ ω, (obs e W 1).raw t a I ω ∂μ) =
      ∫ p, (obs e sample 1).raw t a I p ∂μ.map (stopped W 1) := by
  rw [integral_map (h.stopped_meas 1).aemeasurable (sample_raw_meas e 1 t a I).aestronglyMeasurable]
  exact integral_congr_ae (h.raw_stopped e ⟨zero_le_one,le_rfl⟩ t a I).symm

theorem Brownian.scale [IsProbabilityMeasure μ] (h : Brownian μ W) (t : Test) (a : Mode) (I : List Factor)
    (s : ℝ) (hs : 0 < s) (h1 : s ≤ 1) :
    (∫ ω, (obs e W s).raw t a I ω ∂μ) = (s:ℂ) ^ deg a I * ∫ ω, (obs e W 1).raw t a I ω ∂μ := by
  have k := h.rescale hs h1
  simp_rw [rescale_raw e t a I hs]
  rw [integral_const_mul,raw_integral e k,raw_integral e h,k.path_law h]

#print axioms Brownian.scale
end KiwiLean.S0005.Axis.Polar
