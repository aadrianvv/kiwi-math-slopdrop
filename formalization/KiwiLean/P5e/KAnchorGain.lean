import KiwiLean.P5e.KAnchorPair
import KiwiLean.P5e.BonusAmplify

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus Metric

variable {Q : Direction d} {p C₀ H M : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor Q.K Q.v p C₀ μ} {k : ℕ} {r : ℝ≥0} {x y : Path d}

/-- The probability constants work uniformly throughout the triadic induction. -/
theorem anchored_gain (hg₀ : Greedy Q p) (hp₀ : 0 < p) (hC : 0 ≤ C₀)
    (hcap : UnitCap Q p C₀) (C : Cone.Corridor Q.K Q.v p C₀ (weighted Q.v Q.K)) :
    ∃ ε > (0:ℝ), ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score Q x 0 (clock (exitTime Q) x k):ℝ) H ∂world d) / H := by
  obtain ⟨a,ha,b,hb,hpair⟩ := trial_pair hg₀ hp₀ hC hcap C
  have P := greedy_pieces hg₀
  have hh := greedy_steps hg₀
  obtain ⟨hg,hg'⟩ := gain_bounds ha hb
  obtain ⟨ε,hε,_,hprice⟩ := exists_gain (div_pos hg (show (0:ℝ) < 3 by norm_num))
  let p (k : ℕ) := clippedPay Q k ((k:ℝ)^(1+ε))
  have hd : (3:ℝ)^(1+ε) = 3 * (3:ℝ)^ε := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]
  have hD₀ : (3:ℝ) ≤ (3:ℝ)^(1+ε) := by
    calc
      (3:ℝ) = (3:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hD₁ : (3:ℝ)^(1+ε) ≤ 4 := by rw [hd]; linarith
  have hp₁ : 1/4 ≤ p 1 := by
    dsimp [p]
    rw [Nat.cast_one,Real.one_rpow,clippedPay,process,anchored_one P hh]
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
      have hs := anchored_step hg₀ hk ha hb (hpair k _ hk hH ih) hH hD₀ hD₁
      have he : (3*k:ℕ) = 3^(j+1) := by dsimp [k]; rw [pow_succ']
      have hs' : (3*p k + gain a b*(1-p k))/(3:ℝ)^(1+ε) ≤ p (3*k) := by
        simpa only [p, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3)
          (by positivity : (0:ℝ) ≤ k)] using hs
      rw [← he]
      exact one_step hg.le hg' (by positivity) (by rw [hd]; linarith) ih hs'
  refine ⟨ε,hε,fun j => ?_⟩
  dsimp only
  rw [← normalized_score Q (hh.mono fun _ hx => hx.1) (exitTime Q)]
  exact hp j

#print axioms anchored_gain

end
end KiwiLean.P5e.KBonus
