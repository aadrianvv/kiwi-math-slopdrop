module

public import KiwiLean.P5a.Drift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit parameters for the multiscale construction of `sharpwalk/lower.md`. -/

@[expose] public section

namespace KiwiLean.P5a

open Real
open scoped Classical

/-- Each completed scale contributes a fixed fraction of the required logarithmic
drift. The cutoff inequality means the next scale `u = 16⁻ʰ` no longer qualifies. -/
theorem query_rounds_lower {D ε k : ℝ} {h : ℕ}
    (hε : 0 < ε) (hD : 1 < D) (hd : (100 / ε)^30 ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k)
    (hstop : ε * k ≤ 100 * D ^ (1 / 3 : ℝ) * 16^h) :
    1 ≤ (h : ℝ) ∧ log k ≤ (12 * log 16) * h := by
  have hDp : 0 < D := by linarith
  have hk' := (Real.one_lt_rpow hD (by norm_num : (0 : ℝ) < 2 / 5)).trans_le hk
  have hkp : 0 < k := by linarith
  have h₁ := Real.log_le_log (by positivity) hd
  rw [Real.log_pow, Real.log_div (by norm_num) hε.ne'] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  have h₂ := Real.log_le_log (by positivity) hk
  rw [Real.log_rpow hDp] at h₂
  have h₃ := Real.log_le_log (by positivity) hstop
  rw [Real.log_mul hε.ne' hkp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hDp, Real.log_pow] at h₃
  have hbound : log k ≤ (12 * log 16) * h := by linarith only [h₁, h₂, h₃]
  refine ⟨?_, hbound⟩
  have hh : h ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, mul_zero] at hbound
    exact (Real.log_pos hk').not_ge hbound
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh

/-- An arbitrarily small positive perturbation size can satisfy all constant
comparisons, independently of the eventual choice of the density threshold. -/
theorem exists_query_scale {c C ε₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ 4 * (C * ε^2) ≤ c * √ε ∧
      c * √ε / (2 * (12 * log 16)) ≤ 1 := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  let ε := min (min 1 ε₀) (min (c / (4 * C)) ((2 * (12 * log 16) / c)^2))
  have hp : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : ε ≤ c / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : ε ≤ (2 * (12 * log 16) / c)^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hp, h₂, ?_, ?_⟩
  · have hε : ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [le_div_iff₀ (by positivity)] at h₃
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h₃ hp.le] :
      4 * (C * ε^2) ≤ c * ε) (mul_le_mul_of_nonneg_left hε hc.le)
  · have hs := Real.sqrt_le_iff.mpr ⟨by positivity, h₄⟩
    rw [le_div_iff₀ hc] at hs
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- First choose the perturbation size, then choose a sufficiently large density
threshold. The auxiliary lower bound `d₀` may depend arbitrarily on the scale. -/
theorem exists_query_parameters {c C ε₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (d₀ : ℝ → ℝ) :
    ∃ ε d : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ d₀ ε ≤ d ∧ 1 < d ∧ (100 / ε)^30 ≤ d ∧
      2 ≤ d * (c * √ε) ∧ 4 * (C * ε^2) ≤ c * √ε ∧
      c * √ε / (2 * (12 * log 16)) ≤ 1 := by
  obtain ⟨ε, hp, hε, hb, hg⟩ := exists_query_scale hc hC hε₀
  let d := max (max (d₀ ε) 2) (max ((100 / ε)^30) (2 / (c * √ε)))
  refine ⟨ε, d, hp, hε, (le_max_left _ _).trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans (le_max_right _ _), ?_, hb, hg⟩
  exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))

/-- The moment estimates with their original dependence on `ε` give a drift
proportional to `log k`, uniformly in the number of scales. -/
theorem query_split_drift {ι : Type*} [Fintype ι] (p X : ι → ℝ)
    {D d c C ε k : ℝ} {h : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hd : 1 < d) (hD : d ≤ D)
    (hdε : (100 / ε)^30 ≤ d) (hdc : 2 ≤ d * (c * √ε)) (hb : 4 * (C * ε^2) ≤ c * √ε)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hstop : ε * k ≤ 100 * D ^ (1 / 3 : ℝ) * 16^h)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hsupport : ∀ i, X i = 0 ∨ D / 2 ≤ X i)
    (hmean : c * √ε * D ^ (1 / 3 : ℝ) * h ≤ ∑ i, p i * (X i - D))
    (hvar : (∑ i, p i * (X i - D)^2) ≤ C * ε^2 * D ^ (4 / 3 : ℝ) * h)
    (hfail : (∑ i, p i * (if X i = 0 then 1 else 0)) ≤ 1 / D^20) :
    D ^ (2 / 3 : ℝ) + c * √ε / (2 * (12 * log 16)) * log k ≤
      ∑ i, p i * X i ^ (2 / 3 : ℝ) ∧
    (∑ i, p i * (max d (X i))⁻¹) ≤ D⁻¹ := by
  obtain ⟨hh, hL⟩ := query_rounds_lower hε (hd.trans_le hD) (hdε.trans hD) hk hstop
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 16)
  exact sharp_split_drift p X hd.le hD (by positivity) hdc hb hh (by positivity) hL
    hp hsum hsupport hmean hvar hfail

end KiwiLean.P5a
