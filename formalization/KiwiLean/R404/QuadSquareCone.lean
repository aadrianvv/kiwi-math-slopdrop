import KiwiLean.R404.QuadContainment

/-! At every center two lattice layers inside a rhombus
there is an approach cone with width half the scale and bounded
aspect ratio. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def lengthScale (n : ℕ) := (n:ℝ)/2

theorem scales : Nested sites lengthScale := by
  intro c cp cs
  filter_upwards [nested c cp cs] with n ok j hj
  have eq (m k : ℕ) : c*lengthScale m/lengthScale k = c*m/k := by
    unfold lengthScale
    rw [← mul_div_assoc,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [eq,eq]
  exact ok j hj

theorem cone {n : ℕ} (big : 4 ≤ n) {x : Site} (inset : x ∈ sites (n-2)) :
    Cone (sites n) 0 (center x) (lengthScale n) 4 := by
  have lower : (4:ℝ) ≤ n := by exact_mod_cast big
  have bound (b : Bool) : |coord b (center x)| ≤ n-2 := by
    rw [center_coord]
    have h : |(axis b x:ℝ)| ≤ ((n-2:ℕ):ℝ) := by exact_mod_cast inset b
    rwa [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] at h
  refine ⟨by unfold lengthScale;linarith,?_,?_⟩
  · rw [sub_zero,center_norm]
    have l : |(x.1:ℝ)| ≤ n := (show |(x.1:ℝ)| ≤ ((n-2:ℕ):ℝ) by exact_mod_cast inset true).trans
      (by exact_mod_cast Nat.sub_le n 2)
    have r : |(x.2:ℝ)| ≤ n := (show |(x.2:ℝ)| ≤ ((n-2:ℕ):ℝ) by exact_mod_cast inset false).trans
      (by exact_mod_cast Nat.sub_le n 2)
    have a := sq_le_sq.mpr (l.trans (le_abs_self _))
    have b := sq_le_sq.mpr (r.trans (le_abs_self _))
    rw [← sq_le_sq₀ (show 0 ≤ euclideanRadius x from norm_nonneg _)
      (by unfold lengthScale;positivity),euclideanRadius_sq]
    unfold lengthScale
    linarith [sq_nonneg ((x.1:ℝ)-x.2),sq_nonneg (n:ℝ)]
  intro t ht y hy
  simp only [along,zero_add,sub_zero] at hy
  apply inner
  intro b
  have h := coord_dist b y ((t:ℂ)*center x)
  have old := abs_sub_abs_le_abs_sub (coord b y) (coord b ((t:ℂ)*center x))
  have le := old.trans h
  rw [coord_scale,abs_mul,abs_of_nonneg ht.1] at le
  have near := mem_ball.mp hy
  unfold lengthScale at near
  linarith only [near,le,mul_le_mul_of_nonneg_left (bound b) ht.1,
    mul_le_mul_of_nonneg_right lower (sub_pos.mpr ht.2).le]

#print axioms cone
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
