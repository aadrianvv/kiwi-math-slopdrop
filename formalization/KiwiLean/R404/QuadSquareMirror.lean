import KiwiLean.R404.QuadMirror

/-! The two diagonals of the rhombus give perpendicular
reflection axes. Both reflections preserve the tiles, not merely
their centers. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate
theorem mirror_tiles {V : Set Site} {a : ℂ} (ha : ‖a‖ = 1) (f : Site → Site)
    (keep : MapsTo f V V) (send : ∀ x, mirror a (center x) = center (f x)) :
    MapsTo (mirror a) (tileRegion V) (tileRegion V) := by
  have iso (z w : ℂ) : dist (mirror a z) (mirror a w) = dist z w := by
    rw [dist_eq_norm,dist_eq_norm,← mirror_norm ha (z-w)]
    simp only [mirror,map_sub,mul_sub]
  intro z hz
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨r,rp,?_⟩
  intro w close
  have near : mirror a w ∈ ball z r := by
    rw [mem_ball,← iso,mirror_twice ha]
    exact close
  obtain ⟨x,m,h⟩ := mem_union.mp (sub near)
  refine mem_union.mpr ⟨f x,keep m,?_⟩
  intro y
  rw [← iso w (center (f x)),← send,mirror_twice ha,← iso w (center y),send y]
  exact h _

namespace Square
def flip : ℂ := ⟨1/2,sqrt 3/2⟩

theorem flip_unit : ‖flip‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
  change 1/2*(1/2) + sqrt 3/2*(sqrt 3/2) = (1:ℝ)^2
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem flip_center (x : Site) : mirror flip (center x) = center (x.2,x.1) := by
  apply Complex.ext
  · change 1/2*((x.1:ℝ)+x.2/2)-sqrt 3/2*(-(sqrt 3*x.2/2)) = (x.2:ℝ)+x.1/2
    linarith only [congrArg (fun y : ℝ => y*(x.2:ℝ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  change 1/2*(-(sqrt 3*x.2/2))+sqrt 3/2*((x.1:ℝ)+x.2/2) = sqrt 3*x.1/2
  ring

theorem swap (n : ℕ) : MapsTo (mirror flip) (tileRegion (sites n)) (tileRegion (sites n)) :=
  mirror_tiles flip_unit (fun x => (x.2,x.1))
    (fun _ m => member.mpr (member.mp m).symm) flip_center

theorem reverse (n : ℕ) : MapsTo (mirror (-flip)) (tileRegion (sites n)) (tileRegion (sites n)) := by
  apply mirror_tiles (by rw [norm_neg,flip_unit]) (fun x => (-x.2,-x.1))
  · intro x hx
    simpa only [member,abs_neg] using (member.mp hx).symm
  intro x
  rw [mirror,neg_mul]
  change -mirror flip (center x) = _
  rw [flip_center]
  apply Complex.ext
  · change -((x.2:ℝ)+x.1/2) = ((-x.2:ℤ):ℝ)+((-x.1:ℤ):ℝ)/2
    push_cast;ring
  change -(sqrt 3*x.1/2) = sqrt 3*((-x.1:ℤ):ℝ)/2
  push_cast;ring

#print axioms swap
#print axioms reverse
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
