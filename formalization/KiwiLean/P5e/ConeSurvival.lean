import KiwiLean.P5e.ConeMoment
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Assumptions of the cone extension. The power bound is an explicit
hypothesis; this module does not postulate or prove the spherical exit law. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Real Set Filter
noncomputable section

/-- Two-sided comparison with t^(-p/2) for t ≥ 1. -/
def ExitPower (p : ℝ) (S : ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t : ℝ, 1 ≤ t →
    c ≤ t^(p/2)*S t ∧ t^(p/2)*S t ≤ C

theorem exitPower_of_asymptotic {p c : ℝ} {S : ℝ → ℝ} (hp : 0 < p) (hc : 0 < c)
    (hs : Antitone S) (hu : ∀ t, 1 ≤ t → S t ≤ 1)
    (ha : Tendsto (fun t ↦ t^(p/2)*S t) atTop (nhds c)) : ExitPower p S := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and
      ((ha.eventually (lt_mem_nhds (show c/2 < c by linarith))).and
        (ha.eventually (gt_mem_nhds (show c < 2*c by linarith)))))
  have h := hT T le_rfl
  have ht : 0 < T := zero_lt_one.trans_le h.1
  have hh : 0 < S T := pos_of_mul_pos_right
    ((show 0 < c/2 by positivity).trans h.2.1) (rpow_nonneg ht.le _)
  refine ⟨min (c/2) (S T),by positivity,max (2*c) (T^(p/2)),by positivity,fun t h₁ ↦ ?_⟩
  rcases le_total T t with h₂|h₂
  · exact ⟨(min_le_left _ _).trans (hT t h₂).2.1.le,
      (hT t h₂).2.2.le.trans (le_max_left _ _)⟩
  have ht' := zero_lt_one.trans_le h₁
  exact ⟨(min_le_right _ _).trans ((hs h₂).trans
    (le_mul_of_one_le_left (hh.le.trans (hs h₂)) (one_le_rpow h₁ (by positivity)))),
    ((mul_le_of_le_one_right (rpow_nonneg ht'.le _) (hu t h₁)).trans
      (rpow_le_rpow ht'.le h₂ (by positivity))).trans (le_max_right _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- If μ t is the restricted law of (B(t)-v)/√t on survival up to t,
then this is the *unnormalized* second moment of B(t)-v on that event. -/
def second (μ : ℝ → Measure E) (t : ℝ) : ℝ := t * ∫ z, ‖z‖^2 ∂μ t

/-- The non-PDE inputs, kept separate. The moment inequality follows by
dropping the second half of the survival condition and using centering
in Euclidean coordinates. The last inequality uses a free Gaussian
increment of covariance I/2 after scaling. -/
structure KernelBounds (K : Set E) (ν : Measure E) (μ : ℝ → Measure E) (D : ℝ) : Prop where
  pos : 0 < D
  subprob : ∀ t, 0 < t → (μ t).real univ ≤ 1
  outside : ∀ t, 1 ≤ t → (μ t).real Kᶜ = (μ t).real univ
  int : ∀ t, 1 ≤ t → Integrable (fun z : E ↦ ‖z‖^2) (μ t)
  base : ∀ t, 1 ≤ t → t ≤ 2 → second μ t ≤ D
  step : ∀ t, 1 ≤ t → second μ (2*t) ≤ second μ t + D*t*(μ t).real univ
  last : ∀ t, 1 ≤ t → ∀ A : Set E, MeasurableSet A → ν A ≠ ⊤ →
    (μ t).real A ≤ D*(μ (t/2)).real univ*ν.real A

variable {K : Set E} {ν : Measure E} {μ : ℝ → Measure E} {D p : ℝ}

theorem KernelBounds.weighted (h : KernelBounds K ν μ D) (hp : 0 < p) (hp' : p < 2)
    (he : ExitPower p (fun t ↦ (μ t).real univ)) :
    ∃ c > (0:ℝ), ∃ M > (0:ℝ), ∃ L > (0:ℝ), ∀ t : ℝ, 1 ≤ t →
      c ≤ t^(p/2)*(μ t).real Kᶜ ∧
      t^(p/2) * (∫ z, ‖z‖^2 ∂μ t) ≤ M ∧
      ∀ A : Set E, MeasurableSet A → ν A ≠ ⊤ → t^(p/2)*(μ t).real A ≤ L*ν.real A := by
  obtain ⟨c,hc,C,hC,hb⟩ := he
  have hd := h.pos
  have hu : ∀ t : ℝ, 0 < t → t^(p/2)*(μ t).real univ ≤ C+1 := by
    intro t ht
    rcases le_total 1 t with hg|hg
    · exact (hb t hg).2.trans (le_add_of_nonneg_right zero_le_one)
    exact ((mul_le_of_le_one_right (rpow_nonneg ht.le _) (h.subprob t ht)).trans
      (rpow_le_one ht.le hg (by positivity))).trans (le_add_of_nonneg_left hC.le)
  have hc' : D ≤ D*(C+1) := le_mul_of_one_le_right hd.le (le_add_of_nonneg_left hC.le)
  have hr : ∀ t : ℝ, 1 ≤ t → second μ (2*t) ≤ second μ t + D*(C+1)*t^(1-p/2) := by
    intro t ht
    have ht' := zero_lt_one.trans_le ht
    refine (h.step t ht).trans (add_le_add le_rfl ?_)
    rw [rpow_sub ht',rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = D*(t^(p/2)*(μ t).real univ)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu t ht') hd.le) ht'.le
  obtain ⟨M,hM,hf⟩ := dyadic_moment (by linarith : 0 < 1-p/2) (by positivity : 0 < D*(C+1))
    (second μ) (fun t ht ht' ↦ (h.base t ht ht').trans hc') hr
  refine ⟨c,hc,M,hM,D*(2:ℝ)^(p/2)*(C+1),by positivity,fun t ht ↦ ?_⟩
  have ht' := zero_lt_one.trans_le ht
  refine ⟨by rw [h.outside _ ht]; exact (hb t ht).1,?_,fun A hA hf' ↦ ?_⟩
  · have hh := hf t ht
    rw [second,rpow_sub ht',rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
    apply le_of_mul_le_mul_left _ ht'
    linarith only [hh]
  · have hh : t^(p/2) = (2:ℝ)^(p/2)*(t/2)^(p/2) := by
      rw [← mul_rpow (by norm_num) (by positivity),show 2*(t/2) = t by ring]
    refine (mul_le_mul_of_nonneg_left (h.last t ht A hA hf') (rpow_nonneg ht'.le _)).trans ?_
    rw [hh]
    calc
      _ = D*2^(p/2)*((t/2)^(p/2)*(μ (t/2)).real univ)*ν.real A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hu (t/2) (by positivity)) (by positivity)) measureReal_nonneg

#print axioms exitPower_of_asymptotic
#print axioms KernelBounds.weighted
end
end KiwiLean.P5e.Cone
