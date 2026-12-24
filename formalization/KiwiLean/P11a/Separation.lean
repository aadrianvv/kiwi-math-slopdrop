import KiwiLean.P11a.WitnessCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic

/-! The two quantitative endpoint bounds imply that no common order function exists.
The counting bounds themselves are hypotheses of this module. -/

namespace KiwiLean.P11a

open Filter Asymptotics
open scoped Topology

theorem no_common_order_of_endpoint_bounds
    {J L small large : ℕ → ℝ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hJ : Tendsto J atTop atTop)
    (hL : ∀ᶠ z in atTop, 0 < L z)
    (hs : ∀ᶠ z in atTop, small z ≤ C * J z * (Real.log (J z)) ^ 12 / L z)
    (hl : ∀ᶠ z in atTop, c * J z ^ 2 / L z ≤ large z) :
    ¬ ∃ (g : ℕ → ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      (∀ᶠ z in atTop, A * g z ≤ small z ∧ large z ≤ B * g z) := by
  rintro ⟨g,A,B,hA,hB,hg⟩
  let e := A*c/(2*(B*C))
  have he : 0 < e := by dsimp [e]; positivity
  have hal : ∀ᶠ z in (atTop : Filter ℕ), ‖Real.log (J z) ^ 12‖ ≤ e * ‖J z‖ := ((Real.isLittleO_pow_log_id_atTop (n := 12)).comp_tendsto hJ).def he
  have hJ' : ∀ᶠ z in atTop, 1 < J z := hJ.eventually (eventually_gt_atTop 1)
  have hc' : ∀ᶠ _z in (atTop : Filter ℕ), False := by
    filter_upwards [hL, hs, hl, hg, hal, hJ'] with z hz hsz hlz hgz hpow hjz
    have hj0 : 0 < J z := by linarith
    have hlog := Real.log_nonneg hjz.le
    have hpow' : Real.log (J z)^12 ≤ e * J z := by
      simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg hlog _), abs_of_pos hj0] using hpow
    have h₀ : A * (c * J z^2 / L z) ≤ B * (C * J z * Real.log (J z)^12 / L z) :=
      calc
        _ ≤ A * large z := mul_le_mul_of_nonneg_left hlz hA.le
        _ ≤ A * (B * g z) := mul_le_mul_of_nonneg_left hgz.2 hA.le
        _ = B * (A * g z) := by ring
        _ ≤ B * small z := mul_le_mul_of_nonneg_left hgz.1 hB.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hsz hB.le
    have h₁ : (A*c*J z) * J z ≤ (B*C*Real.log (J z)^12) * J z := by
      simp only [← mul_div_assoc] at h₀
      have hh := (div_le_div_iff_of_pos_right hz).mp h₀
      convert hh using 1 <;> ring
    have h₂ := (mul_le_mul_iff_of_pos_right hj0).mp h₁
    have heq : B*C*e = A*c/2 := by
      dsimp [e]
      field_simp
    have h₃ : A*c*J z ≤ A*c/2*J z := calc
      _ ≤ B*C*Real.log (J z)^12 := h₂
      _ ≤ B*C*(e*J z) := mul_le_mul_of_nonneg_left hpow' (mul_pos hB hC).le
      _ = _ := by rw [← mul_assoc,heq]
    have hprod : 0 < A*c*J z := by positivity
    linarith
  exact (by infer_instance : NeBot (atTop : Filter ℕ)).ne (eventually_false_iff_eq_bot.mp hc')

noncomputable def L (z : ℕ) : ℝ := Real.log z
noncomputable def J (z : ℕ) : ℝ := Real.log (L z)
noncomputable def cutoff (z : ℕ) : ℕ := ⌊(J z)^100⌋₊
noncomputable def normalizedCount (e z : ℕ) : ℝ :=
  (counted 11 (z^e) (cutoff z) z).card / ((z : ℝ)^e)

/-- The actual eleven-divisor counts, at the same lower and upper divisor
cutoffs, cannot have one common order once the stated endpoint estimates
are established. -/
theorem no_common_order_for_Count_of_bounds
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hs : ∀ᶠ z in atTop, normalizedCount 2 z ≤ C * J z * (Real.log (J z)) ^ 12 / L z)
    (hl : ∀ᶠ z in atTop, c * J z ^ 2 / L z ≤ normalizedCount 4 z) :
    ¬ ∃ (g : ℕ → ℕ → ℝ) (A B : ℝ), 0 < A ∧ 0 < B ∧
      (∀ᶠ z in atTop, A * g (cutoff z) z ≤ normalizedCount 2 z ∧
        normalizedCount 4 z ≤ B * g (cutoff z) z) := by
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  have hL' := hL.eventually (eventually_gt_atTop (0 : ℝ))
  have no := no_common_order_of_endpoint_bounds hC hc hJ hL' hs hl
  rintro ⟨g,A,B,hA,hB,hg⟩
  exact no ⟨fun z => g (cutoff z) z,A,B,hA,hB,hg⟩

#print axioms no_common_order_for_Count_of_bounds
end KiwiLean.P11a
