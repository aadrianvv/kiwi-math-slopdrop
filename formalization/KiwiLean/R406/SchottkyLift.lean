import KiwiLean.R406.FactorLog
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Two logarithmic lifts put a function omitting zero and one into a plane with a relatively dense set removed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky

theorem disk_exp {g : ℂ → ℂ} {R : ℝ} (p : 0 < R)
    (d : DifferentiableOn ℂ g (ball 0 R)) (ne : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0) :
    ∃ L, DifferentiableOn ℂ L (ball 0 R) ∧ ∀ z ∈ ball (0:ℂ) R, exp (L z) = g z := by
  obtain ⟨H,_,dH,e⟩ := disk_log p d ne
  exact ⟨fun z => log (g 0) + H z, dH.const_add _,fun z hz => by
    rw [exp_add,exp_log (ne 0 (mem_ball_self p)),←e z hz]⟩

theorem disk_cosh {g : ℂ → ℂ} {R : ℝ} (p : 0 < R)
    (d : DifferentiableOn ℂ g (ball 0 R))
    (ne : ∀ z ∈ ball (0:ℂ) R, ∀ k : ℤ, g z ≠ k) :
    ∃ H, DifferentiableOn ℂ H (ball 0 R) ∧ ∀ z ∈ ball (0:ℂ) R, cosh (H z) = g z := by
  have n : ∀ z ∈ ball (0:ℂ) R, g z ^ 2 - 1 ≠ 0 := by
    intro z hz
    rw [show g z^2-1 = (g z - 1)*(g z+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by simpa using ne z hz 1))
      (by rw [←sub_neg_eq_add];exact sub_ne_zero.mpr (by simpa using ne z hz (-1)))
  obtain ⟨L,dl,el⟩ := disk_exp (g := fun z => g z^2-1) p ((d.pow 2).sub_const _) n
  let S := fun z => exp (L z / 2)
  have ds : DifferentiableOn ℂ S (ball 0 R) := (dl.div_const 2).cexp
  have inv (z) (hz : z ∈ ball (0:ℂ) R) : (g z + S z)*(g z-S z) = 1 := by
    rw [←sq_sub_sq, sq (S z)]
    unfold S
    rw [←exp_add,add_halves,el z hz]
    ring
  obtain ⟨H,dH,eH⟩ := disk_exp (g := fun z => g z + S z) p (d.add ds)
    (fun z hz => left_ne_zero_of_mul_eq_one (inv z hz))
  refine ⟨H,dH,fun z hz => ?_⟩
  rw [Complex.cosh,exp_neg,eH z hz,inv_eq_of_mul_eq_one_right (inv z hz)]
  ring

end Schottky
end KiwiLean.R406
