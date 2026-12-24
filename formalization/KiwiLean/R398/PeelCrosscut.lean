import KiwiLean.R398.PeelCutStrip

/-!
# A short crosscut at any boundary point, uniformly in the domain

Given a physical scale d and a relative tolerance η, some disk level
between a fixed fraction of h and h/8 either misses the physical ball
of radius 8d entirely or has physical diameter at most ηd, globally.
No regularity of the polygon or its boundary enters the constants.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut

def factor (η : ℝ) := exp (-(200000/η^2))/8

theorem factor_pos (η : ℝ) : 0 < factor η := div_pos (exp_pos _) (by norm_num)

theorem factor_le (η : ℝ) : factor η ≤ 1/8 := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 8)
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem levels {h η d : ℝ} (hp : 0 < h) (ep : 0 < η) (dp : 0 < d) :
    ∃ A B : ℝ, A < B ∧ exp A = factor η*h ∧ exp B = h/8 ∧
      4*(20*d)^2 < (B-A)*(η*d/8)^2 := by
  let B := log (h/8)
  have read : exp B = h/8 := exp_log (by positivity)
  have len : 0 < 200000/η^2 := by positivity
  refine ⟨B-200000/η^2,B,sub_lt_self _ len,?_,read,?_⟩
  · rw [sub_eq_add_neg,exp_add,read,factor];ring
  · rw [sub_sub_cancel]
    have eq : 200000/η^2*(η*d/8)^2 = 3125*d^2 := by field_simp;ring
    linarith only [eq,sq_pos_of_pos dp]

end Crosscut

open Crosscut

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

theorem narrow_crosscut {b : ℂ} (unit : ‖b‖ = 1) (z : ℂ) {d h η : ℝ}
    (dp : 0 < d) (hp : 0 < h) (ep : 0 < η) (es : η ≤ 1) :
    ∃ l ∈ Ioo (factor η*h) (h/8),
      ∀ a ∈ tileRegion V, dist (D.project a) b = l → dist a z ≤ 8*d →
        ∀ w ∈ tileRegion V, dist (D.project w) b = l → dist w a < η*d := by
  let F := D.map ∘ polar b
  have diff : DifferentiableOn ℂ F Crosscut.strip :=
    D.regular.1.comp (show DifferentiableOn ℂ (polar b) Crosscut.strip by unfold polar;fun_prop)
      (polar_into unit)
  have inj : InjOn F Crosscut.strip :=
    (D.left.injOn.mono ball_subset_closedBall).comp (polar_injective unit) (polar_into unit)
  obtain ⟨A,B,lt,left,right,wide⟩ := levels hp ep dp
  obtain ⟨x,hx,short⟩ := narrow strip_open diff inj z lt (mul_pos ep dp) (by positivity) wide
  refine ⟨exp x,⟨left ▸ exp_lt_exp.mpr hx.1,right ▸ exp_lt_exp.mpr hx.2⟩,?_⟩
  intro a ha level cap w hw lev
  obtain ⟨s,hs,eq⟩ := polar_onto unit (D.onto ha) level
  obtain ⟨t,ht,eq'⟩ := polar_onto unit (D.onto hw) lev
  have ca : F (Crosscut.point x s) = a := by
    rw [show F = D.map ∘ polar b from rfl,Function.comp_apply,eq,D.right (subset_closure ha)]
  have cw : F (Crosscut.point x t) = w := by
    rw [show F = D.map ∘ polar b from rfl,Function.comp_apply,eq',D.right (subset_closure hw)]
  obtain ⟨len,arc⟩ := strip_interval hs ht
  have cmp := short s t len arc
  rw [ca,cw] at cmp
  exact cmp (by linarith only [cap,mul_le_mul_of_nonneg_right es dp.le,dp])

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
