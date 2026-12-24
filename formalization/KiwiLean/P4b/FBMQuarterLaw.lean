import KiwiLean.P4b.FBMIntegral
import Mathlib.Probability.BrownianMotion.Basic

/-! The Brownian specialization and the Gaussian endpoint/area pair. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
open scoped unitInterval NNReal
noncomputable section

variable (F : FBM (1/2)) {r : ℝ}

theorem brownian_second {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ ω, F.B s ω * F.B t ω ∂F.μ) = s := by
  rw [F.second s t hs (hs.trans hst),fractionalCov,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hst)]
  norm_num
  ring

theorem brownian : IsBrownianReal (fun t : ℝ≥0 ↦ F.B t) F.μ where
  toIsPreBrownianReal := (F.gaussian.comp_right (fun t : ℝ≥0 ↦ (t : ℝ))).isPreBrownianReal_of_covariance
    (fun t ↦ F.centered t) (fun s t hst ↦ by
      change cov[F.B s,F.B t;F.μ] = _
      simp only [covariance,F.centered,sub_zero]
      exact F.brownian_second s.2 hst)
  cont := Filter.Eventually.of_forall fun ω ↦ (F.paths ω).comp continuous_subtype_val

theorem brownian_area_second (hr : 0 < r) :
    (∫ ω, F.area ω r * F.area ω r ∂F.μ) = r^3/3 := by
  rw [F.area_second (by norm_num) hr le_rfl,areaCov]
  norm_num [show (2:ℝ)*(1/2)+1 = (↑(2:ℕ) : ℝ) by norm_num,
    show (2:ℝ)*(1/2)+2 = (↑(3:ℕ) : ℝ) by norm_num]
  ring

theorem brownian_area_mixed (hr : 0 < r) :
    (∫ ω, F.B r ω * F.area ω r ∂F.μ) = r^2/2 := by
  rw [F.area_weighted (F.gaussian.hasGaussianLaw_eval r).memLp_two hr]
  have he : (∫ u in (0:ℝ)..r, ∫ ω, F.B r ω * F.B u ω ∂F.μ) = ∫ u in (0:ℝ)..r, u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hr.le] at hu
    simp_rw [mul_comm (F.B r _) (F.B u _)]
    exact F.brownian_second hu.1 hu.2
  rw [he,integral_id]
  simp

def pair (r : ℝ) (b : Bool) (ω : F.Ω) := if b then F.area ω r else F.B r ω

theorem pair_gaussian (hr : 0 < r) : IsGaussianProcess (F.pair r) F.μ where
  hasGaussianLaw J := by
    let L : C(I, ℝ) →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun i ↦
      if i.val then areaCLM r r else ContinuousMap.evalCLM ℝ (rescale r r)
    have he : (fun ω ↦ J.restrict (fun i ↦ F.pair r i ω)) = L ∘ F.block r := by
      funext ω i
      change F.pair r i.val ω =
        (if i.val then areaCLM r r else ContinuousMap.evalCLM ℝ (rescale r r)) (F.block r ω)
      cases i with
      | mk i hi =>
        cases i
        · exact (F.block_rescale hr hr.le le_rfl ω).symm
        · exact (F.areaCLM_block hr hr.le le_rfl ω).symm
    rw [he]
    exact (F.block_law r).map _

theorem pair_centered (hr : 0 < r) (b : Bool) : (∫ ω, F.pair r b ω ∂F.μ) = 0 := by
  cases b
  · exact F.centered r
  · exact F.area_centered hr

theorem pair_second (hr : 0 < r) (b c : Bool) :
    0 ≤ cov[F.pair r b,F.pair r c;F.μ] := by
  simp only [covariance,F.pair_centered hr,sub_zero]
  cases b <;> cases c
  · exact hr.le.trans_eq (F.brownian_second hr.le le_rfl).symm
  · change 0 ≤ ∫ ω, F.B r ω * F.area ω r ∂F.μ
    rw [F.brownian_area_mixed hr]
    positivity
  · change 0 ≤ ∫ ω, F.area ω r * F.B r ω ∂F.μ
    simp_rw [mul_comm (F.area _ r) (F.B r _)]
    rw [F.brownian_area_mixed hr]
    positivity
  · change 0 ≤ ∫ ω, F.area ω r * F.area ω r ∂F.μ
    rw [F.brownian_area_second hr]
    positivity

#print axioms brownian
#print axioms pair_gaussian
#print axioms pair_second
end
end KiwiLean.P4b.FBM
