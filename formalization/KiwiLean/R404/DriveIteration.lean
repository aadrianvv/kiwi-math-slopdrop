import KiwiLean.R404.DriveOrder

/-! Iterate the monotone comparison up to first entry into the
outer layer. All errors are additive, including errors accumulated
during visits to the innermost layer. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem order_chain {d T ρ : ℝ} {a f : ℝ → ℝ} (h : Reference d T a f)
    (dp : 0 < d) (ds : d ≤ 1/4) (ep : 0 < ε) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K)
    (thin : 2*K*mesh ε ≤ d/10) (rp : 0 ≤ ρ) (low : ∀ t ∈ Icc 0 T, -ρ ≤ a t + f t)
    {k : ℕ} (hk : k ≤ layerHit P.toPlan d ω) (ht : clock P ω k ≤ T)
    (near : ∀ j < k, ∀ v ∈ Icc (clock P ω j) (clock P ω (j+1)), |a v - start P ω j| ≤ ρ) :
    lagGap P ω f k ≤ slack d ρ (mesh ε) K +
      penalty d (mesh ε) A T (4*K*mesh ε*visits P.toPlan.trace ε ω) := by
  let u := mesh ε
  have up : 0 < u := mesh_pos ep
  have nn (i) : 0 ≤ clock P ω i :=
    (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le _))
  have pos (i) : 0 ≤ ∑ j ∈ Finset.range i, fee P ω j :=
    Finset.sum_nonneg fun j _ => fee_nonneg P ω ep kp j
  have bound (i) (hi : i ≤ k) :
      lagGap P ω f i ≤ slack d ρ u K +
        penalty d u A (clock P ω i) (∑ j ∈ Finset.range i, fee P ω j) := by
    induction i with
    | zero =>
      rw [lagGap,lag_zero,clock_zero,h.1,sub_self,abs_zero,Finset.sum_range_zero]
      unfold penalty slack
      positivity
    | succ i ih =>
      have le := (clock_mono P ω hi).trans ht
      have prior := ih (Nat.le_of_succ_le hi)
      have debit : 0 ≤ penalty d u A (clock P ω i) (∑ j ∈ Finset.range i, fee P ω j) := by
        have := nn i
        have pay := pos i
        unfold penalty
        positivity
      have s := order_step P ω h dp ds ep kp ap ak thin low (lt_of_lt_of_le hi hk) le (near i hi)
      apply s.trans
      apply (add_le_add_left (max_le prior (le_add_of_nonneg_right debit)) _).trans
      rw [Finset.sum_range_succ]
      unfold penalty inc u
      exact le_of_eq (by ring)
  apply (bound k le_rfl).trans
  have less := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (hk.trans (hit_bound P.toPlan d ω))) (f:=fee P ω)
    (fun j _ _ => fee_nonneg P ω ep kp j)
  rw [fee_sum] at less
  unfold penalty u
  gcongr

end ChartPlan
#print axioms ChartPlan.order_chain

end
end KiwiLean.R404.Triangular.Drive
