import KiwiLean.P5a.TinyWindow
import KiwiLean.P5a.DualBlock

/-! Translate the free convolution-law estimates to the free test operator
of the killed crossing calculation. Only ordinary independent increments
are involved in these estimates. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory Filter Set KiwiLean.P5a.Tiny
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

theorem free_sumLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Test f) (n : ℕ) (z : ℝ) :
    free μ n f z = ∫ x, f (z+x) ∂sumLaw μ n := by
  induction n generalizing z with
  | zero => simp [free,sumLaw]
  | succ n ih =>
    rw [free,sumLaw,integral_conv (hf.shift z).int]
    simp_rw [ih,add_assoc]

/-- Every convention for the endpoints of a half-open bin is allowed.
The two tests can also be used independently for non-indicators. -/
def FreeWindowBounds (μ : Measure ℝ) (A c C : ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, Test f →
    (∀ x, x ∉ Icc a b → f x = 0) → ∀ z, free μ n f z ≤ C * ((b-a)/√n)) ∧
  ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, Test f →
    (∀ x, x ∈ Ioo a b → f x = 1) → ∀ z : ℝ, z-A*√n ≤ a → b ≤ z+A*√n →
    c * ((b-a)/√n) ≤ free μ (n+n) f z

theorem free_windows {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
    (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hm : (∫ x, x ∂μ) = 0) (hv : 0 < ∫ x, x^2 ∂μ) {A : ℝ} (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FreeWindowBounds μ A c C := by
  obtain ⟨c,C,hc,hC,hu,hl⟩ := tiny_windows hμ hD hm hv hA
  refine ⟨c/4,C/2,by positivity,by positivity,?_,?_⟩
  · intro n hn a b hab f hf ho z
    rw [free_sumLaw μ hf]
    have hw : 0 < (b-a)/2 := by linarith
    have H := hu n hn _ hw ((a+b)/2-z) _ (hf.shift z).int
      (fun x => (hf.2 (z+x)).2) (fun x hx => ho _ (by
        intro h
        have h₁ := h.1
        have h₂ := h.2
        exact (not_le.mpr hx) (abs_le.mpr ⟨by linarith,by linarith⟩)))
    exact H.trans_eq (by ring)
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hl
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
    intro a b hab f hf hi z ha hb
    rw [free_sumLaw μ hf]
    obtain ⟨hs,hs'⟩ := two_sqrt hp
    have hu' := mul_le_mul_of_nonneg_left hs hA.le
    have hw : 0 < (b-a)/2 := by linarith
    have H := hN (n+n) (hn.trans (Nat.le_add_right n n)) _ hw (by linarith)
      ((a+b)/2-z) (abs_le.mpr ⟨by linarith,by linarith⟩) _ (hf.shift z).int
      (fun x => (hf.2 (z+x)).1) (fun x hx => hi _ (by
        obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
        exact ⟨by linarith,by linarith⟩))
    refine le_trans ?_ H
    calc
      _ = c * ((b-a)/2 / (2*√n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div₀ hw.le le_rfl (by positivity) hs') hc.le

end
end KiwiLean.P5a.Crossing.Dual.Local