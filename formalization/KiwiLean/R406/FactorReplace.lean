import KiwiLean.R406.FactorReflect

/-! Replace an entire function by one with the same boundary modulus and no zeros in the inner half-disk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Disk

theorem replace {g : ℂ → ℂ} {R M : ℝ} (d : Differentiable ℂ g) (rp : 0 < R)
    (gp : 0 < ‖g 0‖) (b : ∀ z, ‖z‖ = R → ‖g z‖ ≤ M) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ‖g 0‖ ≤ ‖k 0‖ ∧
      (∀ z : ℂ, ‖z‖ = R → ‖k z‖ = ‖g z‖) ∧ ∀ z ∈ ball (0:ℂ) (R/2), k z ≠ 0 := by
  by_contra failure
  have large (n : ℕ) : ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ (n+1:ℝ) * ‖g 0‖ ≤ ‖k 0‖ ∧
      ∀ z : ℂ, ‖z‖ = R → ‖k z‖ = ‖g z‖ := by
    induction n with
    | zero => exact ⟨g,d,by simp,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨f,df,le,eq⟩ := ih
      have le' : ‖g 0‖ ≤ ‖f 0‖ := le_trans (le_mul_of_one_le_left gp.le
        (le_add_of_nonneg_left (Nat.cast_nonneg n))) le
      have ff : ¬ ∀ z ∈ ball (0:ℂ) (R/2), f z ≠ 0 :=
        fun e => failure ⟨f,df,le',eq,e⟩
      push Not at ff
      obtain ⟨w,hw,gw⟩ := ff
      obtain ⟨k,dk,lk,ek⟩ := reflect_zero df rp (mem_ball_zero_iff.mp hw) gw
      exact ⟨k,dk,by push_cast;linarith,fun z hz => (ek z hz).trans (eq z hz)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (M / ‖g 0‖)
  obtain ⟨k,dk,le,eq⟩ := large n
  have b0 := upper (M := M) dk rp (fun z hz => (eq z hz).trans_le (b z hz))
    (show ‖(0:ℂ)‖ < R by simpa using rp)
  linarith [(div_lt_iff₀ gp).mp hn]

end Disk
end KiwiLean.R406
