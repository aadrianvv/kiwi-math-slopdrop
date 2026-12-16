import KiwiLean.R398.PeelInverseSlope
import KiwiLean.R398.PeelConvex
import KiwiLean.R398.PeelTileLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform power mesh on closed tiles

The inverse derivative estimate is integrable up to the endpoint
of every spoke, because the interior radius falls only linearly.
A continuous barrier handles the boundary without differentiating
the chart there. No regularity constant of the polygon is used.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real
open scoped Topology
noncomputable section

def slopeFactor (m : ℝ) := 1024 * (m / 1024)^(-holder) * ((1:ℝ)/2)^(holder-1)

def fence (m t : ℝ) := (slopeFactor m / holder) * (1-(1-t)^holder)

theorem fence_deriv (m : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fence m) (slopeFactor m * (1-t)^(holder-1)) t := by
  have pow := ((hasDerivAt_id' t).const_sub 1).rpow_const
    (p := holder) (Or.inl (sub_pos.mpr ht).ne')
  apply ((pow.const_sub 1).const_mul (slopeFactor m / holder)).congr_deriv
  have ne := holder_pos.ne'
  field_simp

theorem fence_cont (m : ℝ) : Continuous (fence m) :=
  continuous_const.mul (continuous_const.sub ((continuous_const.sub continuous_id').rpow_const
    (fun _ => Or.inr holder_pos.le)))

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

theorem spoke_distance {s : Site} {z : ℂ} (hs : s ∈ V) (hit : z ∈ tile s) :
    dist (D.project z) (D.project (center s)) ≤ slopeFactor (radius V) / holder := by
  let f := fun t => D.project (spoke s z t) - D.project (center s)
  let df := fun t => (z-center s)*deriv D.project (spoke s z t)
  have cont : ContinuousOn f (Icc 0 1) :=
    (D.back.2.comp (by unfold spoke;fun_prop) (spoke_closed hs hit)).sub continuousOn_const
  have dfAt (t : ℝ) (ht : t ∈ Ico 0 1) : HasDerivAt f (df t) t := by
    have mem := spoke_inside hs hit ht (mem_ball_self (half_pos (sub_pos.mpr ht.2)))
    have hd := D.back.1.differentiableAt (isOpen_interior.mem_nhds mem)
    exact (hd.hasDerivAt.scomp t (spoke_diff s z t)).sub_const _
  have bound (t : ℝ) (ht : t ∈ Ico 0 1) :
      ‖df t‖ ≤ slopeFactor (radius V) * (1-t)^(holder-1) := by
    have tp := sub_pos.mpr ht.2
    have le := D.slope (half_pos tp) (spoke_inside hs hit ht)
    rw [show (1-t)/2=(1/2)*(1-t) by ring,mul_rpow (by norm_num) tp.le,
      ← mul_assoc] at le
    unfold df
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [← dist_eq_norm];exact tile_bound hit)).trans le
  have zero : ‖f 0‖ ≤ fence (radius V) 0 := by simp [f,spoke_zero,fence]
  have res := image_norm_le_of_norm_deriv_right_le_deriv_boundary' cont
    (fun t ht => (dfAt t ht).hasDerivWithinAt) zero (fence_cont _).continuousOn
    (fun _ ht => (fence_deriv _ ht.2).hasDerivWithinAt) bound (right_mem_Icc.mpr zero_le_one)
  rw [dist_eq_norm]
  simpa only [f,spoke_one,fence,sub_self,zero_rpow holder_pos.ne',sub_zero,mul_one] using res

end DiskMap

def tileConstant := 2 * 1024 * (1024:ℝ)^holder * ((1:ℝ)/2)^(holder-1) / holder

theorem tileConstant_pos : 0 < tileConstant := by
  have pos := holder_pos
  unfold tileConstant
  positivity

theorem DiskMap.power_mesh {V : Set Site} (D : DiskMap V) :
    D.Mesh (tileConstant * radius V ^ (-holder)) := by
  intro s hs z hz w hw
  have eq : tileConstant * radius V ^ (-holder) = 2 * (slopeFactor (radius V) / holder) := by
    rw [tileConstant,slopeFactor,div_rpow D.pos.le (by norm_num),
      rpow_neg (by norm_num : (0:ℝ) ≤ 1024),div_inv_eq_mul]
    ring
  rw [eq]
  have tri := dist_triangle (D.project z) (D.project (center s)) (D.project w)
  rw [dist_comm (D.project (center s)) (D.project w)] at tri
  linarith only [tri,D.spoke_distance hs hz,D.spoke_distance hs hw]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
