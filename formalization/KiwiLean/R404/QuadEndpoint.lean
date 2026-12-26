import KiwiLean.R404.QuadSquareNear
import KiwiLean.R404.QuadOpposite
import KiwiLean.R404.QuadLower

/-! An endpoint of an exterior label lies on the tile of
one of its two terminal sites. A nearly complete run therefore
has one image point near each of the two relevant corners. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def pairClose (n : ℕ) (w : Bool) (x y : ℂ) :=
  ∃ t : Bool, dist ((charts n).project x) (image n w t) < 1/100 ∧
    dist ((charts n).project y) (image n w (!t)) < 1/100

theorem close_runs : ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
    ∀ w l h, Run w n l h →
    |((l-1+rise w:ℤ):ℝ)+n| ≤ δ*n → |((h+rise w:ℤ):ℝ)-n| ≤ δ*n →
    ∀ x ∈ Arc.joins (sites n) (column w n l h),
    ∀ y ∈ Arc.joins (sites n) (column w n l h), x ≠ y → pairClose n w x y := by
  obtain ⟨d,dp,est⟩ := uniform (by norm_num : (0:ℝ) < 1/100)
  refine ⟨d/2,by positivity,?_⟩
  have high := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/d))
  filter_upwards [est,high] with n ok enough w l h run low hi x hx y hy diff
  have rate := (div_le_iff₀ dp).mp enough
  have near (t : Bool) (j : ℤ)
      (sm : |((j+rise w:ℤ):ℝ)-(innerX (!t) n:ℝ)| ≤ d/2*n)
      (z : ℂ) (hit : z ∈ triangle w n j) (mem : z ∈ inside n) :
      dist ((charts n).project z) (image n w t) < 1/100 := by
    refine ok z mem _ (tile_subset_closure (vertex_mem n w t) (center_tile _)) ?_
    have eq : dist (center (innerX w n,j+rise w)) (center (vertex n w t)) =
        |((j+rise w:ℤ):ℝ)-(innerX (!t) n:ℝ)| := by
      rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),center_diff,euclideanRadius_sq,sq_abs]
      simp only [vertex,Prod.fst_sub,Prod.snd_sub,sub_self,Int.cast_zero,Int.cast_sub]
      ring
    exact (dist_triangle _ (center (innerX w n,j+rise w)) _).trans
      (by linarith only [tile_bound hit.1,sm,rate,eq])
  have left := near false (l-1) (by simpa [innerX] using low)
  have right := near true h (by simpa [innerX] using hi)
  have mx := frontier_subset_closure hx.1
  have my := frontier_subset_closure hy.1
  rcases run.junction hx with a|a <;> rcases run.junction hy with b|b
  · exact (diff (unique _ _ _ a b)).elim
  · exact ⟨false,left _ a mx,right _ b my⟩
  · exact ⟨true,right _ a mx,left _ b my⟩
  exact (diff (unique _ _ _ a b)).elim

#print axioms close_runs
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
