import KiwiLean.R404.TileLogPeriods

/-! Every nowhere vanishing continuous function on a finite
tile domain has a continuous logarithm. Consequently a holomorphic
such function admits a holomorphic square root. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

open Complex Cardy Boundary
variable {V : Set Site} {f : ℂ → ℂ}

theorem continuous_log (dom : Domain V)
    (fc : ContinuousOn f (tileRegion V)) (nz : ∀ z ∈ tileRegion V, f z ≠ 0) :
    ∃ g, Branch f g (tileRegion V) := by
  obtain ⟨_,u⟩ := tile_log fc nz
  obtain ⟨H,val,eq⟩ := correct_log dom u
  choose i t using tile_near
  let G := fun z => H (i z) z
  have inside {x z} (a : z ∈ tile x) (b : z ∈ tileRegion V) : x ∈ V := by
    by_contra miss
    exact tile_outside miss a b
  refine ⟨G,?_,fun z hz => (val _ (inside (t z) hz)).value z ⟨t z,hz⟩⟩
  let D := fun x => tile x ∩ tileRegion V
  have lf : LocallyFinite D := locally_finite_tiles.subset fun _ => inter_subset_left
  have union : tileRegion V = ⋃ x, D x := by
    exact Subset.antisymm (fun z hz => mem_iUnion.mpr ⟨i z,t z,hz⟩)
      (iUnion_subset fun _ => inter_subset_right)
  intro z hz
  rw [ContinuousWithinAt,union,lf.nhdsWithin_iUnion,tendsto_iSup]
  intro x
  by_cases hit : z ∈ closure (D x)
  · have m : z ∈ tile x := closure_minimal inter_subset_left (tile_closed x) hit
    have a := inside m hz
    have agree : EqOn G (H x) (D x) :=
      fun w hw => eq (inside (t w) hw.2) a hw.2 (t w) hw.1
    exact ((val x a).cont.congr agree) z ⟨m,hz⟩
  rw [mem_closure_iff_nhdsWithin_neBot,not_neBot] at hit
  rw [hit]
  exact tendsto_bot

theorem holomorphic_root (dom : Domain V)
    (fd : DifferentiableOn ℂ f (tileRegion V)) (nz : ∀ z ∈ tileRegion V, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (tileRegion V) ∧ ∀ z ∈ tileRegion V, g z ^ 2 = f z := by
  obtain ⟨g,b⟩ := continuous_log dom fd.continuousOn nz
  refine ⟨fun z => exp (g z/2),?_,?_⟩
  · intro z hz
    have n := (show IsOpen (tileRegion V) from isOpen_interior).mem_nhds hz
    have dg : HasDerivAt g (deriv f z / exp (g z)) z := by
      exact HasDerivAt.of_comp_left (b.cont.continuousAt n)
        (hasDerivAt_exp _) (fd.differentiableAt n).hasDerivAt (exp_ne_zero _)
        (by filter_upwards [n] with w hw using b.value w hw)
    exact (dg.differentiableAt.div_const 2).cexp.differentiableWithinAt
  intro z hz
  rw [sq,← exp_add,add_halves,b.value z hz]

#print axioms continuous_log
#print axioms holomorphic_root

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
