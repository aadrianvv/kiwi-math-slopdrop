import KiwiLean.R406.VorosBatch

/-! The mass of each reciprocal tail, including the linear forcing, is controlled by one phase equation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Finset
namespace Batch
variable {ψ : ℝ → ℝ} {δ : ℝ} {n : ℕ} (X : Batch ψ δ n)

theorem nonneg (i : ℕ) : 0 ≤ X.Y i := by
  rcases lt_or_ge i n with e|e
  · exact (X.pos _ e).le
  exact (X.tail _ e).symm.le

theorem le_one (i : ℕ) : X.Y i ≤ 1 :=
  (X.mono (Nat.zero_le _)).trans_eq X.norm

theorem charge (k : Kernel ψ) {i : ℕ} (hi : i < n) :
    X.r + k.c * ∑ j ∈ Ico i n, X.Y j ≤ target δ i * X.Y i := by
  have p := X.pos i hi
  rw [←X.eqn i hi,←sum_range_add_sum_Ico _ hi.le,add_mul,div_mul_cancel₀ _ p.ne',
    add_mul,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  apply add_le_add le_rfl
  refine le_add_of_nonneg_of_le (sum_nonneg (fun j _ =>
    mul_nonneg (k.nonneg (div_nonneg (X.nonneg j) p.le)) p.le)) ?_
  apply sum_le_sum
  intro j hj
  have h := k.lower _ (div_nonneg (X.nonneg j) p.le)
    ((div_le_one p).mpr (X.mono (mem_Ico.mp hj).1))
  simpa only [mul_assoc,div_mul_cancel₀ _ p.ne'] using mul_le_mul_of_nonneg_right h p.le

theorem tail_charge (k : Kernel ψ) {i : ℕ} (hi : i < n) :
    ∑ j ∈ Ico i n, X.Y j ≤ target δ i * X.Y i / k.c :=
  (le_div_iff₀ k.cp).mpr (by rw [mul_comm]; exact (le_add_of_nonneg_left X.rp.le).trans (X.charge k hi))

theorem remainder (k : Kernel ψ) {i m : ℕ} (hi : i < n) (hm : m < n) :
    (target δ i - ∑ j ∈ range m, ψ (X.Y j / X.Y i)) * X.Y i ≤
      (1+k.C/k.c) * (target δ m * X.Y m) := by
  have p := X.pos i hi
  rw [←X.eqn i hi,←sum_range_add_sum_Ico _ hm.le,add_left_comm,add_sub_cancel_left,
    add_mul,div_mul_cancel₀ _ p.ne',Finset.sum_mul,add_mul 1,one_mul]
  have b := X.charge k hm
  have a : 0 ≤ k.c * ∑ j ∈ Ico m n, X.Y j :=
    mul_nonneg k.cp.le (sum_nonneg fun _ _ => X.nonneg _)
  apply add_le_add (by exact (le_add_of_nonneg_right a).trans b)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (X.tail_charge k hm) k.Cp.le)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have E := k.upper _ (div_nonneg (X.nonneg j) p.le)
  simpa only [mul_assoc,div_mul_cancel₀ _ p.ne'] using mul_le_mul_of_nonneg_right E p.le

end Batch
end Voros
end KiwiLean.R406
