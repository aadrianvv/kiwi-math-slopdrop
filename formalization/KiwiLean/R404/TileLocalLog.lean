import KiwiLean.R404.TileTriple
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! A logarithm on the portion of a closed tile inside the
domain exists by convexity. Any two such branches differ by a fixed
period on a nonempty overlap. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

open Complex Cardy Boundary Double
variable {x y : Site} {V : Set Site} {f : ℂ → ℂ}

structure Branch (f g : ℂ → ℂ) (U : Set ℂ) : Prop where
  cont : ContinuousOn g U
  value : ∀ z ∈ U, exp (g z) = f z

theorem convex_log {U : Set ℂ} (cv : Convex ℝ U) (ne : U.Nonempty)
    (fc : ContinuousOn f U) (nz : ∀ z ∈ U, f z ≠ 0) : ∃ g, Branch f g U := by
  let _ := cv.contractibleSpace ne
  let _ := cv.locallyPathConnectedSpace
  obtain ⟨z,hz⟩ := ne
  obtain ⟨g,⟨_,hg⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨U.domRestrict f,continuousOn_iff_continuous_domRestrict.mp fc⟩ (exp_log (nz z hz))
    (fun w => nz w w.property) (a₀ := (⟨z,hz⟩ : U))
  let G := fun w => if h : w ∈ U then g ⟨w,h⟩ else 0
  refine ⟨G,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert map_continuous g
    ext w
    simp [G]
  intro w hw
  simpa [G,hw] using congr($hg (⟨w,hw⟩ : U))

theorem tile_log (fc : ContinuousOn f (tileRegion V)) (nz : ∀ z ∈ tileRegion V, f z ≠ 0) :
    ∃ G : Site → ℂ → ℂ, ∀ x ∈ V, Branch f (G x) (tile x ∩ tileRegion V) := by
  have one (x : Site) (hx : x ∈ V) : ∃ g, Branch f g (tile x ∩ tileRegion V) :=
    convex_log (open_part_convex V x) ⟨center x,center_tile x,Banks.center_in hx⟩
      (fc.mono inter_subset_right) (fun z hz => nz z hz.2)
  choose! G hG using one
  exact ⟨G,hG⟩

theorem overlap_log {g h : ℂ → ℂ} (a : Branch f g (tile x ∩ tileRegion V))
    (b : Branch f h (tile y ∩ tileRegion V)) {u v : ℂ}
    (ui : u ∈ tileRegion V) (ux : u ∈ tile x) (uy : u ∈ tile y)
    (vi : v ∈ tileRegion V) (vx : v ∈ tile x) (vy : v ∈ tile y) :
    g u - h u = g v - h v := by
  let S := (tile x ∩ tileRegion V) ∩ (tile y ∩ tileRegion V)
  have disc : IsDiscrete (exp ⁻¹' ({1} : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (isCoveringMapOn_exp (1:ℂ) (by simp)).discreteTopology_fiber
  have sub : (g-h) '' S ⊆ exp ⁻¹' ({1} : Set ℂ) := by
    rintro _ ⟨w,⟨wx,wy⟩,rfl⟩
    change exp (g w-h w) = 1
    rw [exp_sub,← show exp (h w) = exp (g w) from (b.value w wy).trans (a.value w wx).symm,
      div_self (exp_ne_zero _)]
  have pre : IsPreconnected S :=
    ((open_part_convex V x).inter (open_part_convex V y)).isPreconnected
  have c : ContinuousOn (g-h) S :=
    (a.cont.mono inter_subset_left).sub (b.cont.mono inter_subset_right)
  exact (pre.image _ c).isDiscrete_iff_subsingleton.mp (disc.mono sub)
    ⟨u,⟨⟨ux,ui⟩,uy,ui⟩,rfl⟩ ⟨v,⟨⟨vx,vi⟩,vy,vi⟩,rfl⟩

#print axioms tile_log
#print axioms overlap_log

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
