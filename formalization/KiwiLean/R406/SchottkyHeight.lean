import KiwiLean.R406.SchottkyLift

/-! Represent the logarithmic modulus of a function omitting two values by the imaginary part of an integer-omitting map. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

def height (w : ℂ) := Real.log ‖w‖ / (2 * Real.pi)

theorem integer_lift {f : ℂ → ℂ} {R : ℝ} (p : 0 < R)
    (df : DifferentiableOn ℂ f (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, f z ≠ 0 ∧ f z ≠ 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧
      (∀ z ∈ ball (0:ℂ) R, ∀ k : ℤ, g z ≠ k) ∧
      ∀ z ∈ ball (0:ℂ) R, height (f z) = -(g z).im := by
  obtain ⟨L,dl,e⟩ := disk_exp p df (fun z hz => (ne z hz).1)
  let c : ℂ := 2*Real.pi*I
  have cn : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  let g := fun z => L z / c
  have a (z : ℂ) : L z = g z * c := (div_mul_cancel₀ _ cn).symm
  refine ⟨g,dl.div_const _,?_,?_⟩
  · intro z hz k he
    apply (ne z hz).2
    rw [←e z hz,exp_eq_one_iff]
    exact ⟨k,by rw [a,he]⟩
  · intro z hz
    rw [height,←e z hz,norm_exp,Real.log_exp,a,div_eq_iff Real.two_pi_pos.ne']
    unfold c
    simp

theorem closest (w : ℂ) : ∃ k : ℤ, ‖w-k‖ ≤ 1 + |w.im| := by
  refine ⟨⌊w.re⌋,(norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [sub_re,sub_im,intCast_re,intCast_im,sub_zero]
  exact add_le_add_left (abs_le.mpr ⟨by linarith [Int.floor_le w.re],
    by linarith [Int.lt_floor_add_one w.re]⟩) _

end Schottky
end KiwiLean.R406
