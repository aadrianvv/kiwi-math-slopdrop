import KiwiLean.R406.VorosLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Every limiting normalized reciprocal stays positive. The gap at the self term prevents loss of a finite label. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Finset
namespace Limit
variable {ψ : ℝ → ℝ} {δ : ℝ} (T : Limit ψ δ)
attribute [local instance] Limit.ne

theorem nonneg (i : ℕ) : 0 ≤ T.y i :=
  ge_of_tendsto (T.lim i) (Eventually.of_forall fun n => (T.X n).nonneg i)

theorem anti : Antitone T.y := fun _ _ e =>
  le_of_tendsto_of_tendsto (T.lim _) (T.lim _) (Eventually.of_forall fun n => (T.X n).mono e)

theorem pos (k : Kernel ψ) (hp : 0 ≤ δ) (i : ℕ) : 0 < T.y i := by
  induction i with
  | zero => rw [T.norm];exact zero_lt_one
  | succ i ih =>
    refine (T.nonneg _).lt_of_ne fun e => ?_
    have a := T.remainder k ih (i+1)
    rw [←e,mul_zero,mul_zero,sum_range_succ,div_self ih.ne'] at a
    have d : ∑ j ∈ range i, ψ (T.y j / T.y i) ≤ (i:ℝ)*π :=
      (sum_le_sum (s:=range i) (fun j _ => k.ceiling (T.y j / T.y i))).trans_eq
        (by simp)
    exact (mul_pos (by unfold target;linarith [k.half]) ih).not_ge a

theorem partial_le (k : Kernel ψ) {i : ℕ} (p : 0 < T.y i) (m : ℕ) :
    ∑ j ∈ range m, ψ (T.y j / T.y i) ≤ target δ i := by
  apply le_of_tendsto (T.prefix_limit k p m)
  filter_upwards [T.upto i,T.upto m] with n a b
  rw [←(T.X n).eqn i a,←sum_range_add_sum_Ico _ b.le]
  have q := (T.X n).pos _ a
  exact le_add_of_nonneg_of_le (div_nonneg (T.X n).rp.le q.le)
    (le_add_of_nonneg_right (sum_nonneg fun j _ =>
      k.nonneg (div_nonneg ((T.X n).nonneg j) q.le)))

theorem summable (k : Kernel ψ) : Summable T.y := by
  apply summable_of_sum_range_le T.nonneg (c := target δ 0 / k.c)
  intro n
  have b := T.partial_le k (show 0 < T.y 0 by rw [T.norm];exact zero_lt_one) n
  simp only [T.norm,div_one] at b
  rw [le_div_iff₀ k.cp,mul_comm,Finset.mul_sum]
  exact (sum_le_sum (fun j _ => k.lower (T.y j) (T.nonneg j)
    ((T.anti (Nat.zero_le _)).trans_eq T.norm))).trans b

end Limit
end Voros
end KiwiLean.R406
