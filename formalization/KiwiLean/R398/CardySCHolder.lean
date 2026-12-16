import KiwiLean.R398.CardySCSides

/-!
# Uniform one-third Hölder continuity, including the corners

Shrink the chord joining two points by the cubic depth s³. There
the derivative is bounded by 16/s². The two radial errors are
bounded by 48s each. Taking s³ equal to the original chord length
gives the one-third estimate on the whole closed disk.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {b c s : ℝ} {P : ℂ → ℂ} {z w : ℂ}

theorem Primitive.shrunk_diff (p : Primitive b c P) (h : Separated b c)
    (hs : s ∈ Ioc (0:ℝ) 1) (hz : z ∈ closedBall (0:ℂ) 1) (hw : w ∈ closedBall (0:ℂ) 1) :
    dist (P (shrink z s)) (P (shrink w s)) ≤ 16/s^2 * dist z w := by
  let f (v : ℂ) := P (shrink v s)
  have reg (v : ℂ) (hv : v ∈ closedBall (0:ℂ) 1) :
      HasDerivAt f (integrand b c (shrink v s) * ↑(1-s^3:ℝ)) v := by
    have d := (hasDerivAt_id' v).const_mul ((1-s^3:ℝ):ℂ)
    rw [mul_one] at d
    exact (p.diff _ (shrink_inside hv hs)).comp v d
  have cap (v : ℂ) (hv : v ∈ closedBall (0:ℂ) 1) : ‖deriv f v‖ ≤ 16/s^2 := by
    have le := pow_le_one₀ hs.1.le hs.2 (n := 3)
    rw [(reg v hv).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr le)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (pow_nonneg hs.1.le 3))).trans
      ((le_div_iff₀ (pow_pos hs.1 2)).mpr (h.growth.shrunk hv hs))
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (reg v hv).differentiableAt) cap hw hz

theorem Primitive.short (p : Primitive b c P) (h : Separated b c)
    (hs : s ∈ Ioc (0:ℝ) 1) (hz : z ∈ closedBall (0:ℂ) 1) (hw : w ∈ closedBall (0:ℂ) 1)
    (le : dist z w ≤ s^3) :
    dist (P z) (P w) ≤ 112*s := by
  have cmp := (p.shrunk_diff h hs hz hw).trans
    (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 16/s^2))
  rw [show 16/s^2*s^3 = 16*s by have := hs.1;field_simp] at cmp
  have x := p.radial z hz s hs
  rw [dist_comm] at x
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add x cmp) (p.radial w hw s hs)).trans_eq (by ring))

theorem Primitive.long (p : Primitive b c P)
    (hz : z ∈ closedBall (0:ℂ) 1) (hw : w ∈ closedBall (0:ℂ) 1) :
    dist (P z) (P w) ≤ 96 := by
  have zero {u : ℂ} (hu : u ∈ closedBall (0:ℂ) 1) : dist (P 0) (P u) ≤ 48 := by
    simpa [shrink] using p.radial u hu 1 (right_mem_Ioc.mpr zero_lt_one)
  have a := zero hz
  rw [dist_comm] at a
  exact (dist_triangle _ (P 0) _).trans ((add_le_add a (zero hw)).trans_eq (by norm_num))

theorem Primitive.holder (p : Primitive b c P) (h : Separated b c)
    (hz : z ∈ closedBall (0:ℂ) 1) (hw : w ∈ closedBall (0:ℂ) 1) :
    dist (P z) (P w) ≤ 112*(dist z w)^(1/3:ℝ) := by
  rcases eq_or_ne z w with rfl|d
  · rw [dist_self];positivity
  rcases le_total (dist z w) 1 with le|le
  · have eq : ((dist z w)^(1/3:ℝ))^3 = dist z w := by
      rw [← Real.rpow_mul_natCast dist_nonneg];norm_num
    exact p.short h ⟨Real.rpow_pos_of_pos (dist_pos.mpr d) _,
      Real.rpow_le_one dist_nonneg le (by norm_num)⟩ hz hw eq.ge
  exact (p.long hz hw).trans ((by norm_num : (96:ℝ) ≤ 112).trans
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow le (by norm_num))))

theorem Separated.factor_upper (h : Separated b c) : ‖factor b c‖ ≤ 4/area := by
  have cmp := norm_sub_le τ (1:ℂ)
  rw [tau_unit,norm_one] at cmp
  rw [factor,norm_div,base_unit,div_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.scale_pos]
  exact (mul_le_mul cmp h.scale_upper h.scale_pos.le (by norm_num)).trans_eq (by ring)

def holderConstant := 448 / area
theorem holderConstant_pos : 0 < holderConstant := div_pos (by norm_num) area_pos

theorem model_dist (b c : ℝ) (P : ℂ → ℂ) (z w : ℂ) :
    dist (model b c P z) (model b c P w) = ‖factor b c‖ * dist (P z) (P w) := by
  rw [model,model,dist_eq_norm,dist_eq_norm,← norm_mul]
  congr 1
  ring

theorem Primitive.model_holder (p : Primitive b c P) (h : Separated b c)
    (hz : z ∈ closedBall (0:ℂ) 1) (hw : w ∈ closedBall (0:ℂ) 1) :
    dist (model b c P z) (model b c P w) ≤ holderConstant*(dist z w)^(1/3:ℝ) := by
  rw [model_dist]
  exact (mul_le_mul h.factor_upper (p.holder h hz hw) dist_nonneg
    (div_nonneg (by norm_num) area_pos.le)).trans_eq (by unfold holderConstant;ring)

theorem Primitive.model_bound (p : Primitive b c P) (h : Separated b c)
    (hz : z ∈ closedBall (0:ℂ) 1) : ‖model b c P z‖ ≤ 1 + holderConstant := by
  have cmp := mul_le_mul h.factor_upper (p.long hz (mem_circle c)) dist_nonneg
    (div_nonneg (by norm_num) area_pos.le)
  rw [← model_dist,model_at_C] at cmp
  have s := norm_sub_norm_le (model b c P z) 1
  rw [← dist_eq_norm,norm_one] at s
  have l : 4/area*96 ≤ holderConstant := by
    rw [holderConstant,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) area_pos.le
  linarith only [s,cmp,l]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
