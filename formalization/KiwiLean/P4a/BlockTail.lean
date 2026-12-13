import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Explicit tail estimate for an operator-valued geometric majorant. -/
namespace KiwiLean.P4a.BlockProduct

open Finset
open scoped BigOperators

variable {S : Type*} [NormedAddCommGroup S] [CompleteSpace S]

theorem norm_geometric_tail {f : ℕ → S} {k a : ℝ} (_hk : 0 ≤ k)
    (ha : 0 ≤ a) (ha' : a < 1) (hf : ∀ j, ‖f j‖ ≤ k * a^j) (n : ℕ) :
    ‖(∑' j, f j) - ∑ j ∈ range n, f j‖ ≤ k * a^n * (1-a)⁻¹ := by
  let g : ℕ → ℝ := fun i => k * a^n * a^i
  have hg : Summable g := (summable_geometric_of_lt_one ha ha').mul_left _
  have hx : ∀ i, ‖f (i+n)‖ ≤ g i := by
    intro i
    refine (hf _).trans_eq ?_
    dsimp [g]
    rw [add_comm i n, pow_add, mul_assoc]
  have hs : Summable f := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one ha ha').mul_left k) hf
  have hns : Summable fun i => ‖f (i+n)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx hg
  have htail : (∑' j, f j) - ∑ j ∈ range n, f j = ∑' i, f (i+n) := by
    exact sub_eq_of_eq_add <| (hs.sum_add_tsum_nat_add n).symm.trans (add_comm _ _)
  rw [htail]
  refine (norm_tsum_le_tsum_norm hns).trans ((hns.tsum_mono hg hx).trans_eq ?_)
  rw [show (∑' i, g i) = (k*a^n) * ∑' i, a^i from tsum_mul_left]
  rw [tsum_geometric_of_lt_one ha ha']

end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.norm_geometric_tail
