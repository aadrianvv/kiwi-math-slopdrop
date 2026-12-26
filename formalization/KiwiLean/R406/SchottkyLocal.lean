import KiwiLean.R406.SchottkyWidth
import KiwiLean.R406.SchottkyMiddle

/-! Use the function or its complement according to the omitted value at the middle direction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


def point (θ b : ℝ) (z : ℂ) := rot θ * exp (↑b*z)

theorem point_eq (θ b : ℝ) (z : ℂ) :
    point θ b z = rot (θ+b*z.im) * ↑(Real.exp (b*z.re)) := by
  rw [point,rot_add,mul_assoc]
  congr 1
  rw [rot,ofReal_exp,←exp_add,ofReal_mul,ofReal_mul,
    mul_assoc,←mul_add,add_comm (↑z.im * I),re_add_im]

theorem local_band {a : ℝ} {g : ℂ → ℂ} (ap : 0 < a) (al : a < Real.pi)
    (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (θ : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∃ F : ℂ → ℂ, Band F ∧ ∀ z, ‖g (point θ b z)‖ ≤ 1 + ‖F z‖ := by
  obtain ⟨b,bp,H⟩ := sector_width θ a
  let G := fun z => g (point θ b z)
  have d : Differentiable ℂ G := by unfold G point; fun_prop
  have zero (z) (hz : z ∈ Scaling.strip 4) (e : G z = 0) : rot θ = 1 ∧ z.im = 0 := by
    obtain ⟨t,tp,h⟩ := axis _ e
    rw [point_eq] at h
    apply (H _ hz).1
    rw [←rot_zero]
    exact same_direction tp (Real.exp_pos (b*z.re)) (by rwa [rot_zero,one_mul])
  have one (z) (hz : z ∈ Scaling.strip 4) (e : G z = 1) :
      rot θ ≠ 1 ∧ z.im = 0 := by
    obtain ⟨t,tp,h⟩ := pair _ e
    rw [point_eq] at h
    have r := Real.exp_pos (b*z.re)
    have pi := Real.pi_pos
    rcases h with l|l
    · obtain ⟨u,v⟩ := (H _ hz).2.1 (same_direction tp r l)
      refine ⟨fun h => ap.ne (rot_strict (by linarith) pi (by linarith) al.le ?_),v⟩
      rw [rot_zero,←h,u]
    · obtain ⟨u,v⟩ := (H _ hz).2.2 (same_direction tp r l)
      refine ⟨fun h => ?_,v⟩
      have l := rot_strict (u:=0) (v:= -a) (by linarith) pi (by linarith) (by linarith)
        (by rw [rot_zero,←h,u])
      linarith
  refine ⟨b,bp,?_⟩
  by_cases q : rot θ = 1
  · refine ⟨fun z => 1-G z,⟨d.const_sub _,fun z hz =>
      sub_ne_zero.mpr (fun k => (one z hz k.symm).1 q),fun z hz nz e =>
      nz (zero z hz (sub_eq_self.mp e)).2⟩,fun z => ?_⟩
    simpa [G] using norm_sub_le (1:ℂ) (1-G z)
  exact ⟨G,⟨d,fun z hz e => q (zero z hz e).1,
    fun z hz nz e => nz (one z hz e).2⟩,fun _ => le_add_of_nonneg_left zero_le_one⟩

end Schottky
end KiwiLean.R406
