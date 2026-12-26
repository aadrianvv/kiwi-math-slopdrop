import KiwiLean.R406.RightApprox
import KiwiLean.R406.RightCarry

/-! At least one of the two imaginary half-rays must eventually have modulus greater than one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace PositiveRoots
variable (G : PositiveRoots)


theorem favors {g : ℂ → ℂ} (o : OrderAtMost g 1) (e : ∀ z, G.f z = g (z-1)) :
    ∃ ξ ∈ ({I,-I} : Set ℂ), ∀ᶠ t : ℝ in atTop, 1 < ‖g (ξ*t)‖ := by
  by_contra bad
  have P (ξ : ℂ) (h : ξ ∈ ({I,-I} : Set ℂ)) :
      ∃ (t : ℝ), 1 ≤ t ∧ ‖G.f (ξ*t+1)‖ ≤ 1 ∧ ∃ A : ℝ, 0 ≤ A ∧
        A*(G.roots 0+2) ≤ t ∧ Real.exp 2 < A * ‖G.f (ξ+1)‖ := by
    have q : G.f (ξ+1) ≠ 0 := by
      intro b
      obtain ⟨r,_,u⟩ := G.ray _ b
      have j := congrArg Complex.im u
      rcases h with h|h
      · simp [h] at j
      simp [show ξ = -I from h] at j
    have p := norm_pos_iff.mpr q
    obtain ⟨A,ap,ha⟩ := exists_gt (Real.exp 2 / ‖G.f (ξ+1)‖) |>.imp
      (fun a l => And.intro ((div_pos (Real.exp_pos _) p).trans l).le ((div_lt_iff₀ p).mp l))
    have f : ∃ᶠ t : ℝ in atTop, ¬ 1 < ‖g (ξ*t)‖ :=
      not_eventually.mp (fun j => bad ⟨ξ,h,j⟩)
    obtain ⟨t,nt,t1,ta⟩ := (f.and_eventually ((eventually_ge_atTop 1).and
      (eventually_ge_atTop (A*(G.roots 0+2))))).exists
    exact ⟨t,t1,by rw [e,add_sub_cancel_right];exact le_of_not_gt nt,A,ap,ta,ha⟩
  obtain ⟨t,t1,et,A,ap,at',ha⟩ := P I (by simp)
  obtain ⟨u,u1,eu,B,bp,bu,hb⟩ := P (-I) (by simp)
  let T := max (max ‖I+1‖ ‖I*t+1‖) (max ‖-I+1‖ ‖-I*u+1‖)
  obtain ⟨n,c,p,H⟩ := G.approximate o e T
  rcases le_total 0 (I*c).re with q|q
  · obtain ⟨w,ew,nw⟩ := H (I+1) (le_max_of_le_left (le_max_left _ _))
    obtain ⟨v,ev,nv⟩ := H (I*t+1) (le_max_of_le_left (le_max_right _ _))
    have L := G.carry p ap at' t1 (by simp : I ∈ ({I,-I} : Set ℂ)) q nw nv ew ev
    exact ha.not_ge (L.trans (mul_le_of_le_one_right (Real.exp_pos _).le et))
  obtain ⟨w,ew,nw⟩ := H (-I+1) (le_max_of_le_right (le_max_left _ _))
  obtain ⟨v,ev,nv⟩ := H (-I*u+1) (le_max_of_le_right (le_max_right _ _))
  have b : 0 ≤ (-I*c).re := by rwa [neg_mul,neg_re,neg_nonneg]
  have L := G.carry p bp bu u1 (by simp : -I ∈ ({I,-I} : Set ℂ)) b nw nv ew ev
  exact hb.not_ge (L.trans (mul_le_of_le_one_right (Real.exp_pos _).le eu))

end PositiveRoots
end KiwiLean.R406
