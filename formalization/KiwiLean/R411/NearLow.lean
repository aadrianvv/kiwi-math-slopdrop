import KiwiLean.R411.StationaryComparison

/-! # The near estimate with no excluded neighborhood

When at least 2k+4 derivatives remain, the residual at zero is already
small enough. The estimate applies at every stationary point before
the first node, including ones arbitrarily close to the endpoint.
-/

namespace KiwiLean.R411.Nodes
open Central NearLarge Real

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {Y : ℝ → ℝ} {t : ℝ}

theorem residual_low (hr : 3*k+4 ≤ n) :
    2*(k:ℝ)+1 ≤ ((n-k:ℕ):ℝ)*beta n k := by
  have hn : 3*(k:ℝ)+4 ≤ n := by exact_mod_cast hr
  have hb := scale_pos (show k < n by omega)
  rw [beta,←mul_div_assoc,le_div_iff₀ hb,scale,mul_div_cancel₀ _ (by positivity),
    scale,Nat.cast_add,Nat.cast_one,←mul_div_assoc,le_div_iff₀ (by positivity),
    Nat.cast_sub (by omega : k ≤ n)]
  have he : ((n:ℝ)+k)*(2*((k:ℝ)+1)+1) ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 2*((k:ℝ)+1)+1 ≤ (n:ℝ)-k-1 by linarith) (by positivity : 0 ≤ (n:ℝ)+k)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)-k by linarith)]

theorem NearData.low (D : NearData n k u i Y t) (hr : 3*k+4 ≤ n) :
    |Y t| ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  obtain ⟨F⟩ := D.expansion
  have hb := D.before_mean
  have bp := D.lower.trans hb
  have q := F.near_bound i D.least D.mean (by omega) (by positivity)
    (by exact_mod_cast (show 0 < n-k by omega)) (le_refl 0) D.lower.le D.lower hb
    (fun j => D.near.trans_le (D.least j)) D.upper D.stationary
  rw [D.reciprocal,mul_zero,Real.exp_zero,mul_one,add_zero,sub_zero,div_self bp.ne',
    mul_zero,Real.exp_zero,one_mul] at q
  refine q.trans ?_
  push_cast
  have hh := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
    (by positivity) (residual_low hr)
  refine (add_le_add le_rfl ((min_le_left _ _).trans hh)).trans_eq ?_
  rw [←add_div]
  norm_num

#print axioms NearData.low
end KiwiLean.R411.Nodes
