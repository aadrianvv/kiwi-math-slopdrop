import KiwiLean.P4b.DyadicProbability
import KiwiLean.P4b.GaussianIncrements

/-! Continuity of a fractional Gaussian field on the line via dyadic chaining.
Only increment variance domination is needed, allowing extension by zero
to negative times. No path regularity, joint measurability or independence
of increments is assumed. -/
namespace KiwiLean.P4b
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {h : ℝ}

namespace Dyadic
lemma rate (hh : 0 < h) (m : ℕ) :
    ∃ (b : ℝ) (q : ℕ), 0 < b ∧ b < 1 ∧ b^2 = (2:ℝ)^(-h) ∧ m < q ∧ 2*b^q < 1 := by
  let b := √((2:ℝ)^(-h))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < 1 := by
    have he : b^2 = (2:ℝ)^(-h) := Real.sq_sqrt (by positivity)
    have hl := rpow_lt_one_of_one_lt_of_neg (show (1:ℝ)<2 by norm_num) (show -h < 0 by linarith)
    nlinarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul 2
  rw [mul_zero] at ht
  obtain ⟨q,hq,hs⟩ := ((eventually_gt_atTop m).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨b,q,hb,hb',Real.sq_sqrt (by positivity),hq,hs⟩

lemma gaussian_bound (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, Var[fun ω ↦ X s ω - X t ω; P] ≤ |s-t|^(2*h))
    {b : ℝ} (hb : 0 < b) (he : b^2 = (2:ℝ)^(-h)) (q : ℕ) :
    Bound X P b q (moment q) := by
  let := hg.isProbabilityMeasure
  intro n k c hcp
  have hu : 0 < c * b^n := by positivity
  have hp := hk (point n (k+1)) (point n k)
  have hpow : |point n (k+1) - point n k|^h = b^n*b^n := by
    rw [point_gap,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by positivity),
      mul_comm (n:ℝ),Real.rpow_mul_natCast (by positivity),
      ← mul_pow,← sq,he,Real.rpow_neg (by positivity),inv_pow]
  rw [mul_comm 2,show h*2 = h*((2:ℕ):ℝ) by simp,
    Real.rpow_mul_natCast (abs_nonneg _),hpow] at hp
  have ht := normal_tail hg.hasGaussianLaw_fun_sub
    (centered_diff hg hc (point n (k+1)) (point n k)) (by positivity) hp q hu
  rw [show b^n * b^n / (c * b^n) = b^n / c by field_simp] at ht
  refine le_trans (measureReal_mono ?_) ht
  intro ω hw
  simp only [mem_ofPred] at hw ⊢
  exact hw.le
end Dyadic

open KiwiLean.P4b.Dyadic

theorem fbm_continuous (hh : 0 < h) (hm : ∀ t, Measurable (X t))
    (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, Var[fun ω ↦ X s ω - X t ω; P] ≤ |s-t|^(2*h)) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
        ∀ t, X t =ᵐ[P] B t := by
  let := hg.isProbabilityMeasure
  obtain ⟨b,q,hb,hb',he,hq,hs⟩ := rate hh 0
  refine version hm hb.le hb'
    ((gaussian_bound hg hc hk hb he q).ae hb.le (moment_nonneg q) hq hs) ?_
  intro t
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hl := ((((grid_limit t).sub_const t).abs.rpow_const (p := h) (.inr hh.le)).div_const ε).const_mul
    (Dyadic.moment 1)
  simp only [sub_self,abs_zero, Real.zero_rpow hh.ne', zero_div,mul_zero] at hl
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) ?_ hl
  intro n
  have hv := hk (grid n t) t
  rw [mul_comm 2,show h*2 = h*((2:ℕ):ℝ) by simp,
    Real.rpow_mul_natCast (abs_nonneg _)] at hv
  simpa only [Real.dist_eq,pow_one] using normal_tail hg.hasGaussianLaw_fun_sub
    (centered_diff hg hc (grid n t) t) (by positivity) hv 1 hε

#print axioms fbm_continuous
end
end KiwiLean.P4b
