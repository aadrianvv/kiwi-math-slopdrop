import KiwiLean.R404.TilePrimitive

/-! Every elementary triangle of occupied sites has a common
point of all three tiles inside the open physical domain. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

open Cardy Boundary Double
variable {x y z : Site} {V : Set Site}

theorem overlap (a : x ∈ V) (b : y ∈ V) (e : Near x y) :
    ∃ w ∈ tileRegion V, w ∈ tile x ∧ w ∈ tile y := by
  rcases e with rfl|e
  · exact ⟨center x,Banks.center_in a,center_tile _,center_tile _⟩
  exact ⟨middle x y,Crosscut.middle_inside a b e,middle_tile e,
    by rw [middle_swap]; exact middle_tile (adjacent_symm e)⟩

theorem triple (a : x ∈ V) (b : y ∈ V) (c : z ∈ V)
    (e : Near x y) (f : Near y z) (g : Near x z) :
    ∃ w ∈ tileRegion V, w ∈ tile x ∧ w ∈ tile y ∧ w ∈ tile z := by
  rcases e with rfl|e
  · obtain ⟨w,i,j,k⟩ := overlap a c g
    exact ⟨w,i,j,j,k⟩
  rcases f with rfl|f
  · obtain ⟨w,i,j,k⟩ := overlap a b (Or.inr e)
    exact ⟨w,i,j,k,k⟩
  rcases g with rfl|g
  · obtain ⟨w,i,j,k⟩ := overlap a b (Or.inr e)
    exact ⟨w,i,j,k,j⟩
  let w := (1/3:ℝ) • center x + (2/3:ℝ) •
    ((1/2:ℝ) • center y + (1/2:ℝ) • center z)
  have diff (u : Site) :
      3 * (dist w (center u)^2 - dist w (center x)^2) =
        dist (center x) (center u)^2 + dist (center y) (center u)^2 +
        dist (center z) (center u)^2 - 2 := by
    unfold w
    rw [affine_distances _ _ _ _ _ _ (by norm_num),
      affine_distances _ _ _ _ _ _ (by norm_num),
      dist_self,unit_distance (adjacent_symm e),unit_distance (adjacent_symm g)]
    ring
  have far (u : Site) (hx : x ≠ u) (hy : y ≠ u) (hz : z ≠ u) :
      dist w (center x) < dist w (center u) := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    linarith only [diff u,pow_le_pow_left₀ zero_le_one (separated hx) 2,
      pow_le_pow_left₀ zero_le_one (separated hy) 2,pow_le_pow_left₀ zero_le_one (separated hz) 2]
  have ey : dist w (center y) = dist w (center x) := by
    have d := diff y
    rw [dist_self,unit_distance e,unit_distance (adjacent_symm f)] at d
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have ez : dist w (center z) = dist w (center x) := by
    have d := diff z
    rw [dist_self,unit_distance g,unit_distance f] at d
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have inside : w ∈ tileRegion V :=
    sufficient (s := x) fun _ out => far _ (fun h => out (h ▸ a))
      (fun h => out (h ▸ b)) (fun h => out (h ▸ c))
  have tx : w ∈ tile x := by
    intro u
    by_cases h : x = u ∨ y = u ∨ z = u
    · rcases h with rfl|rfl|rfl
      · exact le_rfl
      · exact ey.symm.le
      exact ez.symm.le
    push Not at h
    exact (far u h.1 h.2.1 h.2.2).le
  exact ⟨w,inside,tx,fun u => ey.le.trans (tx u),fun u => ez.le.trans (tx u)⟩

#print axioms triple

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
