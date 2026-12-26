import KiwiLean.R404.QuadScale

/-! A physical approach cone controls distortion right up to
its vertex. The length is at most B times the width, and m is
a lower bound on conformal radius in units of that width. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : Set Site} {B L m : ℝ} {x z : ℂ}

def along (x z : ℂ) (t : ℝ) := x + (t:ℂ)*(z-x)

structure Cone (V : Set Site) (x z : ℂ) (L B : ℝ) : Prop where
  width : 0 < L
  length : ‖z-x‖ ≤ B*L
  inside : ∀ t ∈ Ico (0:ℝ) 1, ball (along x z t) (L*((1-t)/2)) ⊆ tileRegion V

theorem Cone.regular (h : Cone V x z L B) :
    MapsTo (along x z) (Icc 0 1) (closure (tileRegion V)) := by
  have p : MapsTo (along x z) (Ico 0 1) (tileRegion V) :=
    fun t ht => h.inside t ht (mem_ball_self (mul_pos h.width (half_pos (sub_pos.mpr ht.2))))
  have q := p.closure (by unfold along; fun_prop)
  rwa [closure_Ico (by norm_num : (0:ℝ) ≠ 1)] at q

theorem Cone.slope (h : Cone V x z L B) (D : DiskMap V)
    (bp : 0 < B) (mp : 0 < m) (large : m*L ≤ radius V)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    ‖(z-x)*deriv D.project (along x z t)‖ ≤ B*(slopeFactor m * (1-t)^(holder-1)) := by
  have lp := h.width
  have tp := sub_pos.mpr ht.2
  have le := D.slope (mul_pos lp (half_pos tp)) (h.inside t ht)
  have reduce := rpow_le_rpow_of_nonpos (show 0 < m*L/1024 by positivity)
    (div_le_div_of_nonneg_right large (by norm_num)) (neg_nonpos.mpr holder_pos.le)
  rw [norm_mul]
  refine (mul_le_mul h.length le (norm_nonneg _) (by positivity)).trans ?_
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left reduce (by norm_num))
      (show 0 ≤ (L*((1-t)/2))^(holder-1) by positivity)) (by positivity : 0 ≤ B*L)).trans_eq
  rw [show m*L/1024 = (m/1024)*L by ring, show (1-t)/2 = (1/2)*(1-t) by ring,
    mul_rpow (by positivity) lp.le,mul_rpow lp.le (by positivity),
    mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) tp.le,rpow_neg lp.le,rpow_sub_one lp.ne']
  unfold slopeFactor
  have := rpow_pos_of_pos lp holder
  field_simp

theorem Cone.distance (h : Cone V x z L B) (D : DiskMap V)
    (bp : 0 < B) (mp : 0 < m) (large : m*L ≤ radius V) :
    dist (D.project z) (D.project x) ≤ B*(slopeFactor m / holder) := by
  let f := fun t => D.project (along x z t) - D.project x
  let df := fun t => (z-x)*deriv D.project (along x z t)
  have cont : ContinuousOn f (Icc 0 1) :=
    (D.back.2.comp (by unfold along;fun_prop) h.regular).sub continuousOn_const
  have dfAt (t : ℝ) (ht : t ∈ Ico 0 1) : HasDerivAt f (df t) t := by
    have mem := h.inside t ht (mem_ball_self (mul_pos h.width (half_pos (sub_pos.mpr ht.2))))
    have hd := D.back.1.differentiableAt (isOpen_interior.mem_nhds mem)
    have dz : HasDerivAt (along x z) (z-x) t := by
      unfold along
      exact (((hasDerivAt_id' t).ofReal_comp.mul_const (z-x)).const_add x).congr_deriv (by simp)
    exact (hd.hasDerivAt.scomp t dz).sub_const _
  have zero : ‖f 0‖ ≤ B*fence m 0 := by simp [f,along,fence]
  have res := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cont
    (fun t ht => (dfAt t ht).hasDerivWithinAt) zero
    (continuous_const.mul (fence_cont m)).continuousOn
    (fun t ht => ((fence_deriv m ht.2).const_mul B).hasDerivWithinAt)
    (h.slope D bp mp large) (right_mem_Icc.mpr zero_le_one)
  rw [dist_eq_norm]
  simpa only [Pi.mul_apply,f,along,Complex.ofReal_one,one_mul,add_sub_cancel,fence,sub_self,
    zero_rpow holder_pos.ne',sub_zero,mul_one] using res

#print axioms Cone.distance

end
end KiwiLean.R404.Triangular.QuadLimit
