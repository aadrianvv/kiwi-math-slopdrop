import KiwiLean.R398.PeelTileClosure

/-!
# An adjacent pair shares a genuine edge

A third site center stays at least 3/4 away from the midpoint.
An explicit transverse displacement by 1/16 therefore gives a
second point in both closed tiles. This excludes a vertex-only
contact before any use of conformal charts.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real
open scoped Topology
noncomputable section

theorem middle_swap (x y : Site) : middle x y = middle y x := by rw [middle,add_comm];rfl

theorem middle_half {x y : Site} (e : adjacent x y) : dist (middle x y) (center x) = 1/2 := by
  rw [dist_eq_norm,show middle x y - center x = (center y - center x)/2 by unfold middle;ring,
    norm_div,Complex.norm_ofNat,← dist_eq_norm,unit_distance (adjacent_symm e)]

theorem midpoint_parallelogram (x y : Site) (z : ℂ) :
    dist z (center x)^2 + dist z (center y)^2 =
      2*dist z (middle x y)^2 + dist (center x) (center y)^2/2 := by
  simp only [middle,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
  ring

theorem third_far {x y q : Site} (e : adjacent x y) (hx : q ≠ x) (hy : q ≠ y) :
    3/4 ≤ dist (middle x y) (center q) := by
  have eq := midpoint_parallelogram x y (center q)
  rw [unit_distance e,dist_comm (center q) (middle x y)] at eq
  have a := pow_le_pow_left₀ zero_le_one (separated hx) 2
  have b := pow_le_pow_left₀ zero_le_one (separated hy) 2
  rw [← sq_le_sq₀ (by norm_num) dist_nonneg]
  linarith only [a,b,eq]

theorem middle_only {x y q : Site} (e : adjacent x y) (hit : middle x y ∈ tile q) :
    q = x ∨ q = y := by
  by_contra! h
  exact (by linarith only [third_far e h.1 h.2,hit x,middle_half e] : False)

def transverse (x y : Site) := middle x y + Complex.I*(center x - center y)/16

theorem transverse_dist {x y : Site} (e : adjacent x y) :
    dist (transverse x y) (middle x y) = 1/16 := by
  rw [dist_eq_norm,transverse,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_I,
    one_mul,← dist_eq_norm,unit_distance e]
  norm_num

theorem transverse_equal (x y : Site) :
    dist (transverse x y) (center x) = dist (transverse x y) (center y) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [transverse,middle,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem transverse_mem {x y : Site} (e : adjacent x y) :
    transverse x y ∈ tile x ∩ tile y := by
  have tx : transverse x y ∈ tile x := by
    intro q
    rcases eq_or_ne q x with rfl|a
    · exact le_rfl
    rcases eq_or_ne q y with rfl|b
    · exact (transverse_equal _ _).le
    have left := dist_triangle (transverse x y) (middle x y) (center x)
    have right := dist_triangle (middle x y) (transverse x y) (center q)
    rw [dist_comm (middle x y) (transverse x y)] at right
    linarith only [left,right,transverse_dist e,middle_half e,third_far e a b]
  exact ⟨tx,fun q => (transverse_equal _ _).symm.trans_le (tx q)⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
