import KiwiLean.R406.SchottkyCrossing

/-! Control on two interior parallel lines suffices for exponential growth of the logarithmic modulus on the entire middle strip. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

open Scaling

structure Band (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  nz : ∀ z ∈ strip 4, F z ≠ 0
  no : ∀ z ∈ strip 4, z.im ≠ 0 → F z ≠ 1

def speed := Real.pi/2 + 1

theorem speed_pos : 0 < speed := by unfold speed;positivity

theorem Band.post {F : ℂ → ℂ} (h : Band F) {t : ℝ} (e : |t| = 3/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x →
      cost F (x + anchor t) ≤ B * Real.exp (speed*x) := by
  let G := fun z : ℂ => F (z+anchor t)
  have d : DifferentiableOn ℂ G (strip 1) := by
    have := h.diff
    unfold G
    fun_prop
  have n : ∀ z ∈ strip 1, G z ≠ 0 ∧ G z ≠ 1 := by
    intro z hz
    change |z.im| < 1 at hz
    have b : z + anchor t ∈ strip 4 := by
      change |(z + anchor t).im| < 4
      rw [add_im,anchor_im]
      exact (abs_add_le ..).trans_lt (by linarith)
    refine ⟨h.nz _ b,h.no _ b ?_⟩
    rw [add_im,anchor_im]
    intro bad
    rw [show z.im = -t by linarith,abs_neg,e] at hz
    norm_num at hz
  obtain ⟨B,bp,H⟩ := strip_growth (half_pos Real.pi_pos) (mul_one _) (c:=speed)
    (by unfold speed; linarith) d n
  refine ⟨1+B,by positivity,fun x xp => ?_⟩
  rw [cost,add_mul,one_mul]
  exact add_le_add (Real.one_le_exp (mul_nonneg speed_pos.le xp)) (H x xp)

end Schottky
end KiwiLean.R406
