import KiwiLean.R404.QuadMarks

/-! Stability of a holomorphic disk self-map fixing zero.
A small derivative defect controls the displacement at every point
with a positive lower bound on distance to the circle. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

private theorem disk_quotient {a : ℝ} (ap : 0 < a) (as : a < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    1-(a:ℂ)*w ≠ 0 ∧ ‖(w-a)/(1-a*w)‖ ≤ 1 := by
  have sm : ‖(a:ℂ)*w‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap]
    exact (mul_le_of_le_one_right ap.le hw).trans_lt as
  have ne : 1-(a:ℂ)*w ≠ 0 := sub_ne_zero.mpr fun e => sm.ne (by rw [← e,norm_one])
  refine ⟨ne,?_⟩
  rw [norm_div,div_le_one (norm_pos_iff.mpr ne),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← sub_nonneg]
  have eq : ‖1-(a:ℂ)*w‖^2 - ‖w-a‖^2 = (1-a^2)*(1-‖w‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [eq]
  exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw))

theorem self_estimate {f : ℂ → ℂ} {a : ℝ} (df : DifferentiableOn ℂ f (ball 0 1))
    (into : MapsTo f (ball 0 1) (ball 0 1)) (zero : f 0 = 0)
    (der : deriv f 0 = a) (ap : 0 < a) (as : a ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    dist (f z) z * (1-‖z‖) ≤ 2*(1-a) := by
  let g := dslope f 0
  have diff : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr df
  have small : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [zero]; exact fun _ h => ball_subset_closedBall (into h)
  rcases as.eq_or_lt with rfl|as
  · have eq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div df small
      (mem_ball_self zero_lt_one) (by simp [der]) hz
    simp only [zero,dslope_same,der,Complex.ofReal_one,smul_eq_mul,sub_zero,mul_one,zero_add] at eq
    simp [eq]
  have size {w} (h : w ∈ ball (0:ℂ) 1) : ‖g w‖ ≤ 1 := by
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball df small h
  let p := fun w => (g w-a)/(1-a*g w)
  have reg : DifferentiableOn ℂ p (ball 0 1) :=
    (diff.sub_const _).div ((diff.const_mul _).const_sub _)
      (fun _ h => (disk_quotient ap as (size h)).1)
  have base : p 0 = 0 := by simp [p,g,der]
  have bound : MapsTo p (ball 0 1) (closedBall (p 0) 1) := by
    rw [base]
    exact fun _ h => mem_closedBall_zero_iff.mpr (disk_quotient ap as (size h)).2
  have le := Complex.dist_le_div_mul_dist_of_mapsTo_ball reg bound hz
  rw [base,dist_zero_right,dist_zero_right,div_one,one_mul] at le
  unfold p at le
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (disk_quotient ap as (size hz)).1)] at le
  have eq : 1-(a:ℂ)*g z = (1-g z)+(1-a)*g z := by ring
  have dif : ‖1-(a:ℂ)‖ = 1-a := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr as)]
  have l := norm_sub_le_norm_sub_add_norm_sub (g z) (a:ℂ) 1
  rw [norm_sub_rev (a:ℂ),dif] at l
  have u := norm_add_le (1-g z) ((1-a)*g z)
  rw [← eq,norm_mul,dif,norm_sub_rev (1:ℂ) (g z)] at u
  have b := mul_le_of_le_one_right (sub_pos.mpr as).le (size hz)
  have zp := mem_ball_zero_iff.mp hz
  have arg : f z-z = z*(g z-1) := by
    rw [mul_sub_one]
    congr 1
    simpa only [smul_eq_mul,sub_zero,zero,g] using (sub_smul_dslope f 0 z).symm
  rw [dist_eq_norm,arg,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) zp.le)
    (sub_pos.mpr zp).le).trans
  linarith only [l,le,mul_le_mul_of_nonneg_left (u.trans (add_le_add le_rfl b)) (norm_nonneg z),
    mul_le_of_le_one_left (sub_pos.mpr as).le zp.le]

#print axioms self_estimate

end
end KiwiLean.R404.Triangular.QuadLimit
