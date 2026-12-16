import KiwiLean.R552.VacancySecants

/-!
# Vanishing trial curvature from two finite secants

For the normalized reference values Fₙ(T)→1+T, the ratio comparison
supplies a bound on each reversed logarithm and a lower bound on
its increments. Only fixed positive real arguments occur.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552.Window

structure Control (σ : ℕ → Multiset ℝ) (r : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (b : ℝ) : Prop where
  valid : ∀ᶠ n in atTop, Valid (σ n)
  floor : ∀ᶠ n in atTop, -b ≤ r n
  reference : ∀ T, 0 ≤ T → Tendsto (fun n => F n T) atTop (𝓝 (1+T))
  upper : ∀ T, 0 ≤ T → ∀ᶠ n in atTop, r n + growth (σ n) T ≤ F n T
  increment : ∀ T U, 0 ≤ T → T ≤ U → ∀ᶠ n in atTop,
    F n U - F n T ≤ growth (σ n) U - growth (σ n) T

variable {σ : ℕ → Multiset ℝ} {r : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {b : ℝ} (h : Control σ r F b)
include h

theorem Control.vanishing_curvature :
    Tendsto (fun n => curvature (σ n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (curvature_nonneg _),?_⟩
  intro ε he
  let T := 1 + 3 * Real.exp ((2+b)/ε)
  have ht : 1 ≤ T := by unfold T; exact le_add_of_nonneg_right (by positivity)
  have ht₀ : 0 ≤ T := zero_le_one.trans ht
  have hu : 2+b < ε * Real.log (1+T/3) := by
    rw [mul_comm,← div_lt_iff₀ he,Real.lt_log_iff_exp_lt (by positivity)]
    unfold T
    linarith
  have hf := (((h.reference T ht₀).const_mul 2).sub
    (h.reference (2*T) (by positivity))).add_const b
  have hh := hf.eventually (gt_mem_nhds (show 2*(1+T)-(1+2*T)+b <
    ε*Real.log (1+T/3) by linarith only [hu]))
  filter_upwards [h.valid,h.floor,h.upper T ht₀,h.increment T (2*T) ht₀
    (by linarith only [ht₀]),hh] with n hv hb h₁ h₂ h₃
  apply lt_of_mul_lt_mul_right _ (Real.log_nonneg (by linarith only [ht₀] :
    1 ≤ 1+T/3))
  change 2*F n T-F n (2*T)+b < _ at h₃
  linarith only [secant_drop hv ht,hb,h₁,h₂,h₃]

omit h in
lemma growth_zero (s : Multiset ℝ) : growth s 0 = 0 := by simp [growth,law_one]

theorem Control.center_limit : Tendsto (fun n => center (σ n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have hl := (h.reference 1 zero_le_one).sub (h.reference 0 le_rfl)
    have hh := hl.eventually (lt_mem_nhds (show a < (1+1)-(1+0) by linarith only [ha]))
    filter_upwards [h.valid,h.increment 0 1 le_rfl zero_le_one,hh] with n hv hi he
    rw [growth_zero,sub_zero] at hi
    have hu := (growth_bounds hv zero_le_one).2
    rw [mul_one] at hu
    exact lt_of_lt_of_le he (hi.trans hu)
  · intro a ha
    obtain ⟨T,ht⟩ := exists_gt (max (0:ℝ) ((1+b)/(a-1)))
    have ht₀ := (le_max_left _ _).trans_lt ht
    have ht' := (div_lt_iff₀ (sub_pos.mpr ha)).mp ((le_max_right _ _).trans_lt ht)
    have hl := ((h.reference T ht₀.le).add_const b).add (h.vanishing_curvature.mul_const (T^2))
    have hh := hl.eventually (gt_mem_nhds (show 1+T+b+0*T^2 < a*T by linarith only [ht']))
    filter_upwards [h.valid,h.floor,h.upper T ht₀.le,hh] with n hv hb hi he
    change F n T+b+curvature (σ n)*T^2 < a*T at he
    apply lt_of_mul_lt_mul_right _ ht₀.le
    linarith only [(growth_bounds hv ht₀.le).1,hb,hi,he]

#print axioms Control.vanishing_curvature
#print axioms Control.center_limit
end KiwiLean.R552.Window
