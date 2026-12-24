import KiwiLean.R398.PeelReflection

/-!
# The two alternative block exits and the true other mark

The signed tip has the opposite orientation from the lift used for
the other mark. Thus its final lifted coordinate is x' - w. We
derive (4), (5), (7) from step transport and the last threshold step.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Exit (u w t : ℝ) : Prop where
  hit : u ≤ |w| ∨ u^2 ≤ t
  last : ∃ v s : ℝ, |v| ≤ u ∧ s ≤ u^2 ∧ |w-v| ≤ u ∧ t-s ≤ u^2

namespace Exit

variable {u w t : ℝ} (h : Exit u w t)
include h

theorem bounds : |w| ≤ 2*u ∧ t ≤ 2*u^2 := by
  obtain ⟨v,s,l,r,j,k⟩ := h.last
  constructor
  · linarith only [l,j,abs_sub_abs_le_abs_sub w v]
  · linarith only [r,k]

theorem stop (up : 0 < u) (tp : 0 ≤ t) : u^2 ≤ w^2+t := by
  rcases h.hit with l|r
  · have a := pow_le_pow_left₀ up.le l 2
    rw [sq_abs] at a
    linarith
  · linarith [sq_nonneg w]

end Exit

structure Layer (ε K A : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1/3
  tiny : mesh ε ≤ 1/100
  thin : 2*K*mesh ε ≤ ε
  large : 36 ≤ K
  kernel : 384 ≤ A

theorem kinetic {ε K A w : ℝ} {z y : State} (size : Layer ε K A)
    (gap : ε ≤ 2*π-z.angle) (exit : Exit (mesh ε) w (dt z y))
    (mark : Transport (mesh ε) z.angle (y.angle-w) (dt z y)) :
    Kinetic z y w ε K A := by
  obtain ⟨tip,time⟩ := exit.bounds
  have up := mesh_pos size.positive
  have wide : 32*mesh ε ≤ 2*K*mesh ε := by
    exact mul_le_mul_of_nonneg_right (by linarith only [size.large]) up.le
  have right := size.thin.trans gap
  have motion := mark.motion up size.tiny time z.range.1 (wide.trans right)
  refine ⟨⟨mark.elapsed,time,?_⟩,tip,exit.stop up mark.elapsed,?_,?_⟩
  · have triangle := abs_add_le (y.angle - w - z.angle) w
    rw [show y.angle - w - z.angle + w = dx z y by unfold dx;ring] at triangle
    linarith only [triangle,motion,tip,mul_le_mul_of_nonneg_right size.large up.le]
  · intro left
    have le := mark.left up size.tiny time (left.trans (size.thin.trans size.small))
    unfold dx
    linarith only [le]
  · intro far
    have dist : 32*mesh ε ≤ distEnd z.angle := wide.trans (le_min far right)
    have shift := (mark.far up dist le_rfl time).2
    rw [show centered z y - w = y.angle-w-z.angle-kernel z.angle*dt z y by
      unfold centered dx kernel;ring]
    exact shift.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right size.kernel up.le) mark.elapsed)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
