import KiwiLean.R406.RightFactors

/-! Quantitative gain for the whole finite product on the imaginary half-axes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


def pref (n : ℕ) (z : ℂ) := ∏ i ∈ Finset.range n, ‖1 - z / (G.roots i:ℂ)‖

theorem norm_split (n : ℕ) (z : ℂ) :
    ‖G.f z‖ = G.pref n z * ‖(G.tail n).f z‖ := by
  rw [G.tail_product n,norm_mul,norm_prod,pref]

theorem gain {n : ℕ} (p : 0 < n) {A t : ℝ} (ap : 0 ≤ A) (ht : A*(G.roots 0+2) ≤ t)
    (tp : 1 ≤ t) {ξ : ℂ} (h : ξ ∈ ({I,-I} : Set ℂ)) :
    A * G.pref n (ξ+1) ≤ G.pref n (ξ*t+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  clear p
  induction m with
  | zero =>
    simpa [pref] using first_gain (G.roots_pos 0) ap ht h
  | succ m ih =>
    unfold pref at *
    rw [Finset.prod_range_succ,Finset.prod_range_succ (n:=m+1)
      (f:=fun i => ‖1 - (ξ*t+1) / (G.roots i:ℂ)‖),←mul_assoc]
    exact mul_le_mul ih (compare_factor (G.roots_pos _) tp h) (norm_nonneg _)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))

end PositiveRoots
end KiwiLean.R406
