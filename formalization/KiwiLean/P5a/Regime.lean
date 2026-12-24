module

public import KiwiLean.P5a.RegimeScales
public import KiwiLean.P5a.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The multiscale window at large density

The same lower threshold on the density works for all dyadic branching
factors in the prescribed range and every positive integral child width.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

open Real Filter ProbabilityTheory MeasureTheory Finset

/-- Count-error threshold used for the entire split. -/
noncomputable def threshold (k m : ℕ) : ℝ := (m : ℝ) / (100 * k)

/-- Deterministic hypotheses of the grid, allocation and reward estimates. -/
structure Regime (D : ℝ) (k m a h : ℕ) (δ : ℝ) : Prop where
  density : (m : ℝ) = D * k * a
  child : 1 ≤ a
  roots : k * a ≤ m
  window : Window k m h δ
  slope : 2 * δ * h ≤ 1 / 4
  grid : TentGrid k h
  count : 1 ≤ h
  cost : log k ≤ 1000 * h
  scan_small : (scanLength h : ℝ) ≤ D ^ (1 / 30 : ℝ)
  scan : (scanLength h : ℝ) ≤ D ^ (1 / 15 : ℝ)
  low : 2 * (k : ℝ) ≤ threshold k m
  high : threshold k m ≤ m
  tail : let u := threshold k m
         (k : ℝ) * ((2 : ℝ)^scanLength h *
           (2 * exp (-min ((u/2)^2 / (m*a*k)) (u/2/a) / 128))) ≤ 1 / D^20
  small : 1 / D^20 ≤ 1 / 2048

variable {D ε δ : ℝ} {k m a h : ℕ}

/-- Explicit sufficient conditions at one density, in terms of its thirtieth root. -/
theorem regime_of_large (he : 0 < ε) (he' : ε ≤ 1) (hD : 1 ≤ D)
    (ht : 10^11 ≤ D ^ (1 / 30 : ℝ)) (het : 100 ≤ ε * D ^ (1 / 30 : ℝ))
    (ha : 1 ≤ a) (hm : (m : ℝ) = D * k * a)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : (k : ℝ) < 2 * D ^ (2 / 5 : ℝ))
    (hdyad : ∃ r : ℕ, k = 2^r) :
    Regime D k m a (rounds D) (ε * D ^ (-1 / 3 : ℝ)) := by
  let t := D ^ (1 / 30 : ℝ)
  have hD' : 0 < D := by linarith
  obtain ⟨htD, hk₀, hs₀, hδ⟩ := scale_identities (ε := ε) hD' (show t = D ^ (1 / 30 : ℝ) from rfl)
  have ht' : 16 ≤ t := by change 10^11 ≤ t at ht; linarith
  have ht₁ : 1 ≤ t := by linarith
  have htp : 0 < t := by linarith
  rw [← hk₀] at hk hk'
  have hk₁ : 1 ≤ (k : ℝ) := (one_le_pow₀ ht₁).trans hk
  have hkp : 0 < (k : ℝ) := by linarith
  have ha₁ : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hap : 0 < (a : ℝ) := by linarith
  obtain ⟨hka, hlo, hhi⟩ := threshold_bounds (by linarith : 400 ≤ t) htD hk₁ hk'.le ha₁ hm
    (show threshold k m = (m : ℝ) / (100 * k) from rfl)
  obtain ⟨hh, hwidth, _⟩ := rounds_bounds ht' htD
  have hs := rounds_slope ht' he' hwidth
  rw [neg_div, ← hδ]
  refine ⟨hm, ha, by exact_mod_cast hka, ?_, hs, rounds_grid hk ht' hwidth hdyad, hh,
    rounds_log ht' htD hkp hk'.le, rounds_scan hwidth, ?_, hlo, hhi, ?_, ?_⟩
  · refine ⟨by exact_mod_cast hkp, ?_, by positivity, by linarith, ?_⟩
    · exact (Nat.cast_le (α := ℝ)).mp ((le_mul_of_one_le_right hkp.le ha₁).trans hka)
    · exact fun _ hj => rounds_cut ht' he het hk hwidth hj
  · rw [← hs₀]
    exact (rounds_scan hwidth).trans
      (by simpa using pow_le_pow_right₀ ht₁ (by decide : 1 ≤ 2))
  · exact failure_estimate ht htD hkp hk'.le hap hm rfl hwidth
  · apply one_div_le_one_div_of_le (by norm_num)
    have h₁ : 2048 ≤ t := by change 10^11 ≤ t at ht; linarith
    exact h₁.trans ((by simpa using pow_le_pow_right₀ ht₁ (by decide : 1 ≤ 30) :
      t ≤ t^30).trans (htD.le.trans (by simpa using pow_le_pow_right₀ hD (by decide : 1 ≤ 20))))

/-- Uniform validity for all sufficiently large densities at fixed amplitude. -/
theorem eventually_regime (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ D : ℝ in atTop, ∀ k m a : ℕ, 1 ≤ a → (m : ℝ) = D * k * a →
      D ^ (2 / 5 : ℝ) ≤ k → (k : ℝ) < 2 * D ^ (2 / 5 : ℝ) →
      (∃ r : ℕ, k = 2^r) → Regime D k m a (rounds D) (ε * D ^ (-1 / 3 : ℝ)) := by
  filter_upwards [eventually_scale he] with D h
  exact fun _ _ _ => regime_of_large he he' h.1 h.2.1 h.2.2

namespace Regime

variable {Ω : Type*} {M : MeasurableSpace Ω} {μ : Measure Ω} {Z : Grid → Ω → ℕ}

/-- The actual failure probability after taking a union over every possible
transcript of the adaptive procedure. -/
theorem failure (w : Regime D k m a h δ)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    μ.real (success Z k m h δ (threshold k m))ᶜ ≤ 1 / D^20 :=
  (w.window.failure hz hm hl w.child w.low w.high).trans w.tail

/-- Gain in queried ranks retained on success, without additional numerical
hypotheses on the tail or the number of histories. -/
theorem successful_gain (w : Regime D k m a h δ)
    (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l) :
    (h : ℝ) * √((k : ℝ) * a * m * δ) / 192 ≤
      ∫ ω, ∑ i ∈ range (scanLength h),
        (success Z k m h δ (threshold k m)).indicator (w.window.schedule.plan.reward Z i) ω ∂μ :=
  w.window.successful_gain hz hm hl w.child w.roots w.low w.high (w.tail.trans w.small)

end Regime

end KiwiLean.P5a.Query
