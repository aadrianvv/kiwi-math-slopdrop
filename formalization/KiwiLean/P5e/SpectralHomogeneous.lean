import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Logarithmic averaging promotes dyadic homogeneity to all positive scales. -/
namespace KiwiLean.P5e.Cone.Mellin
open MeasureTheory Real Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def profile (H : E → ℝ) (p : ℝ) (x : E) (t : ℝ) : ℝ :=
  exp (-p*t) * H (exp t • x)

def homogeneousAverage (H : E → ℝ) (p : ℝ) (x : E) : ℝ :=
  ∫ t in (0:ℝ)..log 2, profile H p x t

theorem profile_periodic {H : E → ℝ} {p : ℝ}
    (hd : ∀ x, H ((2:ℝ) • x) = exp (p*log 2) * H x) (x : E) :
    Function.Periodic (profile H p x) (log 2) := by
  intro t
  unfold profile
  rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_comm (exp t) 2,
    ← smul_smul,hd,← mul_assoc,← exp_add]
  congr 2
  ring

theorem homogeneousAverage_smul {H : E → ℝ} {p : ℝ}
    (hd : ∀ x, H ((2:ℝ) • x) = exp (p*log 2) * H x) {u : ℝ}
    (hu : 0 < u) (x : E) :
    homogeneousAverage H p (u • x) = u^p * homogeneousAverage H p x := by
  have he (t : ℝ) : profile H p (u • x) t = u^p * profile H p x (t+log u) := by
    unfold profile
    rw [rpow_def_of_pos hu,← mul_assoc,← exp_add,
      show exp (t+log u) = exp t * u by rw [Real.exp_add,exp_log hu],smul_smul]
    congr 2
    ring
  unfold homogeneousAverage
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  rw [add_comm (log 2) (log u)]
  simpa only [zero_add] using congrArg (u^p * ·) ((profile_periodic hd x).intervalIntegral_add_eq
    (log u) 0)

theorem homogeneousAverage_continuous {H : E → ℝ} {p : ℝ} (h : Continuous H) :
    Continuous (homogeneousAverage H p) := by
  unfold homogeneousAverage
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold profile
  fun_prop

theorem homogeneousAverage_pos {H : E → ℝ} {p : ℝ} (h : Continuous H)
    {x : E} (hx : ∀ s : ℝ, 0 < s → 0 < H (s • x)) :
    0 < homogeneousAverage H p x := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc : Continuous (profile H p x) := by unfold profile; fun_prop
  have hp (t : ℝ) : 0 < profile H p x t := mul_pos (exp_pos _) (hx _ (exp_pos _))
  exact intervalIntegral.integral_pos hl hc.continuousOn (fun t _ ↦ (hp t).le)
    ⟨0,⟨le_rfl,hl.le⟩,hp 0⟩

/-- Logarithmic averaging preserves the mean law if that law holds on
each dilated copy of a compactly supported averaging measure. -/
theorem homogeneousAverage_mean [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {H : E → ℝ} {p : ℝ} (h : Continuous H)
    (μ : Measure E) [IsFiniteMeasure μ] {K : Set E} (hK : IsCompact K)
    (hμ : ∀ᵐ z ∂μ, z ∈ K) (x : E)
    (hm : ∀ t ∈ Icc (0:ℝ) (log 2),
      (∫ z, H (exp t • z) ∂μ) = H (exp t • x)) :
    (∫ z, homogeneousAverage H p z ∂μ) = homogeneousAverage H p x := by
  let f (t : ℝ) (z : E) := profile H p z t
  have hc : Continuous (Function.uncurry f) := by
    unfold f profile
    fun_prop
  have hl : 0 ≤ log 2 := (log_pos (by norm_num)).le
  have hi : IntegrableOn (Function.uncurry f) (Icc (0:ℝ) (log 2) ×ˢ K) (volume.prod μ) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  have hj : Integrable (Function.uncurry f) ((volume.restrict (uIoc (0:ℝ) (log 2))).prod μ) := by
    rw [uIoc_of_le hl, ← Measure.restrict_eq_self_of_ae_mem hμ, Measure.prod_restrict]
    exact hi.mono_set (Set.prod_mono (fun _ hx ↦ ⟨hx.1.le,hx.2⟩) Subset.rfl)
  unfold homogeneousAverage
  rw [← intervalIntegral_integral_swap hj]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∫ z, exp (-p*t) * H (exp t • z) ∂μ) = exp (-p*t) * H (exp t • x)
  rw [integral_const_mul, hm t (by rwa [uIcc_of_le hl] at ht)]

#print axioms homogeneousAverage_mean
#print axioms homogeneousAverage_smul
#print axioms homogeneousAverage_continuous
#print axioms homogeneousAverage_pos
end
end KiwiLean.P5e.Cone.Mellin
