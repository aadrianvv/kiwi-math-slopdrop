import KiwiLean.R406.SectorBound
import KiwiLean.R406.RateAlgebra

/-! Three decaying rays force an entire function to vanish when every
gap is narrower than the critical opening. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

variable {f : ℂ → ℂ} {ρ a b : ℝ}

theorem sector_bound (rp : 0 < ρ) (ab : a < b) (width : ρ * (b-a) < π)
    (o : OrderAtMost f ρ) (df : Differentiable ℂ f) (ha : RayDecay f a)
    (hb : RayDecay f b) : SectorBound f a b := by
  simpa only [div_one] using sector_bound_div rp ab width o df
    (differentiable_const (1:ℂ)) (fun _ _ _ _ => by simp)
    (by simpa only [div_one] using ha) (by simpa only [div_one] using hb)

theorem RayDecay.turn (ha : RayDecay f a) : RayDecay f (a+2*π) := by
  simpa only [RayDecay,ray_turn] using ha

theorem three_rays_zero (rp : 0 < ρ) (ap : 0 < a) (al : a < π)
    (width : ρ * a < π) (ext : ρ * (2*π-2*a) < π)
    (o : OrderAtMost f ρ) (df : Differentiable ℂ f)
    (dl : RayDecay f (-a)) (dm : RayDecay f 0) (dr : RayDecay f a) :
    ∀ z, f z = 0 := by
  obtain ⟨A,ap',ba⟩ := sector_bound rp (neg_lt_zero.mpr ap)
    (by simpa using width : ρ * (0 - -a) < π) o df dl dm
  obtain ⟨B,bp',bb⟩ := sector_bound rp ap
    (by simpa using width : ρ * (a-0) < π) o df dm dr
  obtain ⟨C,cp',bc⟩ := sector_bound rp (by linarith : a < -a+2*π)
    (by linarith : ρ * (-a+2*π-a) < π) o df dr dl.turn
  have H : Bornology.IsBounded (range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖f 0‖ + A + B + C,?_⟩
    rintro _ ⟨z,rfl⟩
    by_cases hz : z = 0
    · subst z; linarith
    have zp := norm_pos_iff.mpr hz
    let x := Complex.arg (-z)
    have hx : ray x ‖z‖ = z := by
      have E := Complex.norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg] at E
      rw [ray,neg_mul]
      exact (congrArg Neg.neg E).trans (neg_neg z)
    have Q : ‖f (ray x ‖z‖)‖ ≤ ‖f 0‖ + A + B + C := by
      have lx : -π < x := Complex.neg_pi_lt_arg _
      have ux : x ≤ π := Complex.arg_le_pi _
      have p := norm_nonneg (f 0)
      rcases le_total x (-a) with h|h
      · have U := bc (x+2*π) ⟨by linarith,by linarith⟩ _ zp
        rw [ray_turn] at U
        linarith
      rcases le_total x 0 with j|j
      · linarith [ba x ⟨h,j⟩ _ zp]
      rcases le_total x a with k|k
      · linarith [bb x ⟨j,k⟩ _ zp]
      linarith [bc x ⟨k,by linarith⟩ _ zp]
    rwa [hx] at Q
  intro z
  have T : Tendsto (fun r => f (ray 0 r)) atTop (𝓝 (f z)) :=
    tendsto_const_nhds.congr (fun _ => df.apply_eq_apply_of_bounded H z _)
  exact tendsto_nhds_unique T dm

end KiwiLean.R406
