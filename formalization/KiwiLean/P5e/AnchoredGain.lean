import KiwiLean.P5e.AnchorEntrance
import KiwiLean.P5e.BonusAmplify

namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart
open scoped NNReal ENNReal
noncomputable section

/-- Uniform probability coefficients, for the two distinct insertion
events, yield a single positive gain for every triadic scale. -/
theorem anchored_gain {τ : Path → ℝ≥0∞} {μ : Measure Path}
    (P : Pieces μ (parts τ)) (hh : ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps τ x)
    {a b L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ k : ℕ, 0 < k → a/(k:ℝ) ≤ μ.real (parts τ 0 ⁻¹' vertical (L * (k:ℝ)^(3/2:ℝ))))
    (hv : ∀ (k : ℕ) (H : ℝ), 0 < k → 0 < H →
      1/4 ≤ normalized μ (parts τ) (anchoredPay k) H →
      b/(k:ℝ) ≤ μ.real (parts τ 0 ⁻¹' Embedded H (L * (k:ℝ)^(3/2:ℝ)))) :
    ∃ ε > (0:ℝ), ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score x 0 (clock τ x k):ℝ) H ∂μ) / H := by
  obtain ⟨hg,hg'⟩ := gain_bounds ha hb
  obtain ⟨ε,hε,_,hprice⟩ := exists_gain (div_pos hg (show (0:ℝ) < 3 by norm_num))
  let p (k : ℕ) := normalized μ (parts τ) (anchoredPay k) ((k:ℝ)^(1+ε))
  have hd : (3:ℝ)^(1+ε) = 3 * (3:ℝ)^ε := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]
  have hD₀ : (3:ℝ) ≤ (3:ℝ)^(1+ε) := by
    calc
      (3:ℝ) = (3:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hD₁ : (3:ℝ)^(1+ε) ≤ 4 := by rw [hd]; linarith
  have hp₁ : 1/4 ≤ p 1 := by
    dsimp [p]
    rw [Nat.cast_one,Real.one_rpow,anchored_one P hh]
    norm_num
  have hp : ∀ j : ℕ, 1/4 ≤ p (3^j) := by
    -- At k = 0 the implication is not needed; run the induction only
    -- at positive k, where both probability estimates apply.
    intro j
    induction j with
    | zero => simpa using hp₁
    | succ j ih =>
      let k : ℕ := 3^j
      have hk : 0 < k := by dsimp [k]; positivity
      have hH : 0 < (k:ℝ)^(1+ε) := by positivity
      have hs := anchored_step P hh hk ha hb (hu k hk)
        (hv k _ hk hH ih) hH hD₀ hD₁
      have he : (3*k:ℕ) = 3^(j+1) := by dsimp [k]; rw [pow_succ']
      have hs' : (3*p k + gain a b*(1-p k))/(3:ℝ)^(1+ε) ≤ p (3*k) := by
        simpa only [p, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3)
          (by positivity : (0:ℝ) ≤ k)] using hs
      rw [← he]
      exact one_step hg.le hg' (by positivity) (by rw [hd]; linarith) ih hs'
  refine ⟨ε,hε,fun j => ?_⟩
  dsimp only
  rw [← normalized_score (hh.mono fun _ hx => hx.1) τ]
  exact hp j

#print axioms anchored_gain
end
end KiwiLean.P5e.Bonus
