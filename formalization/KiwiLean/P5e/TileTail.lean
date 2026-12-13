import KiwiLean.P5e.TileWords
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! The spatial counting estimate, uniform in the root, in the
occupied set, and in the short function. -/
namespace KiwiLean.P5e.Spatial.Tile
open Filter Real
noncomputable section

theorem dyadic_depth {δ : ℝ} (hd : 0 < δ) :
    ∃ h : ℕ, 0 < h ∧ 1/(2:ℝ)^h ≤ δ/4 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨h,hh,hu⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity)))).exists
  refine ⟨h,hh,?_⟩
  simpa only [div_pow,one_pow] using hu.le

theorem many_bound {δ α : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (ha : 0 < α) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (S : Set ℝ) (f : ℝ → ℝ), Short f → ∀ (n : ℕ) (I : Tile),
        ((many S f δ α n I).card:ℝ) ≤ C * (2:ℝ)^((1-κ)*n) := by
  obtain ⟨h,hh,hs⟩ := dyadic_depth hd
  have hl := log_pos (factor_gt hd hh)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  let κ := log (factor δ h) * α / log 2
  refine ⟨κ,2*h,div_pos (mul_pos hl ha) ht,by positivity,?_⟩
  intro S f hf n I
  apply le_of_mul_le_mul_right _ (exp_pos (log (factor δ h) * (α*n)))
  refine (many_cost S hf hd hu hh hs α n I).trans_eq ?_
  rw [mul_comm ((2:ℝ)^n),mul_assoc (2*(h:ℝ)),rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    ← exp_add]
  have hκ : κ*log 2 = log (factor δ h)*α := div_mul_cancel₀ _ ht.ne'
  have he : κ*log 2*n = log (factor δ h)*α*n := by rw [hκ]
  rw [show log 2 * ((1-κ)*n) + log (factor δ h) * (α*n) = n*log 2 by
    linarith only [he]]
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]

#print axioms many_bound
end
end KiwiLean.P5e.Spatial.Tile