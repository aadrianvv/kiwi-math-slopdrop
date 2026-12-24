import Mathlib.Analysis.Complex.ExponentialBounds
import KiwiLean.P4a.LampertiSeries
import KiwiLean.P4b.FBMContinuous

/-! The exact logarithmic-time correlation gives a globally valid
increment bound, including across unit-block boundaries. -/
namespace KiwiLean.P4a.Moving
open ProbabilityTheory MeasureTheory Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {H t : ℝ}

lemma corr_cost (hh : 0 < H) (hu : H < 1) (ht : 0 ≤ t) :
    2 - 2 * corr H t ≤ 4 * t^(2*H) := by
  have hn : 0 ≤ 1 - exp (-t) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hr : 1 - exp (-t) ≤ 1 := sub_le_self _ (exp_pos _).le
  by_cases hs : t ≤ 1
  · have hb : 1-exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
    have he : exp (H*t) ≤ 4 :=
      (exp_le_exp.mpr ((mul_le_of_le_one_left ht hu.le).trans hs)).trans (by linarith [exp_one_lt_three])
    have hv := mul_le_mul he (rpow_le_rpow hn hb (by positivity : 0 ≤ 2*H))
      (rpow_nonneg hn _) (by norm_num)
    have hl := add_one_le_exp (H*t)
    have hk := add_one_le_exp (-H*t)
    unfold corr
    linarith
  have hp := Real.one_le_rpow (le_of_not_ge hs) (by positivity : 0 ≤ 2*H)
  have hc : 0 ≤ corr H t := by
    have hz := Real.rpow_le_one hn hr (by positivity : 0 ≤ 2*H)
    exact div_nonneg (add_nonneg (exp_pos _).le
      (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hz))) (by norm_num)
  linarith

theorem increment_variance (hh : 0 < H) (hu : H < 1)
    (hg : IsGaussianProcess X P)
    (hk : ∀ s t, cov[X s,X t;P] = corr H |s-t|) (s t : ℝ) :
    Var[fun ω ↦ X s ω - X t ω; P] ≤ 4 * |s-t|^(2*H) := by
  let := hg.isProbabilityMeasure
  have hm (x : ℝ) := (hg.hasGaussianLaw_eval x).memLp_two
  rw [variance_fun_sub (hm _) (hm _),← covariance_self (hg.aemeasurable s),
    ← covariance_self (hg.aemeasurable t),hk,hk,hk,sub_self,sub_self,
    abs_zero,corr_zero hh]
  linarith [corr_cost hh hu (abs_nonneg (s-t))]

def halfBlock (X : ℝ → Ω → ℝ) (m t : ℝ) (ω : Ω) := (1/2:ℝ) * X (m+t) ω

theorem half_bound (hh : 0 < H) (hu : H < 1)
    (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, cov[X s,X t;P] = corr H |s-t|) {b : ℝ}
    (hb : 0 < b) (he : b^2 = (2:ℝ)^(-H)) (q : ℕ) (m : ℝ) :
    P4b.Dyadic.Bound (halfBlock X m) P b q (P4b.Dyadic.moment q) := by
  have hg' : IsGaussianProcess (halfBlock X m) P :=
    (hg.comp_right (fun t ↦ m+t)).smul (fun _ ↦ (1/2:ℝ))
  have hc' (t : ℝ) : ∫ ω, halfBlock X m t ω ∂P = 0 := by
    unfold halfBlock
    rw [integral_const_mul,hc,mul_zero]
  refine P4b.Dyadic.gaussian_bound hg' hc' ?_ hb he q
  intro s t
  have hp := increment_variance hh hu hg hk (m+s) (m+t)
  rw [add_sub_add_left_eq_sub] at hp
  unfold halfBlock
  simp_rw [← mul_sub]
  rw [variance_const_mul]
  linarith

#print axioms half_bound
end
end KiwiLean.P4a.Moving
