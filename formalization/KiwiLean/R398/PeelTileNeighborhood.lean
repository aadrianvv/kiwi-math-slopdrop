import KiwiLean.R398.PeelSquarePaths

/-!
# Local connectedness of the entire physical frontier

Local finiteness supplies a ball meeting only cells which contain
its center. Thus every contact piece inside the ball is convex and
all such pieces of the frontier contain the center, including at a
three-tile corner.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace TileDomain

def centered (z : ℂ) (r : ℝ) : Prop :=
  ∀ w ∈ ball z r, ∀ s : Site, w ∈ tile s → z ∈ tile s

theorem centered_ball (z : ℂ) {ε : ℝ} (ep : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ centered z r := by
  let T := {s : Site | z ∉ tile s}
  have miss : z ∉ unionTiles T := by
    intro hz
    obtain ⟨s,hs,hit⟩ := mem_union.mp hz
    exact hs hit
  obtain ⟨δ,dp,sub⟩ := Metric.mem_nhds_iff.mp ((closed_all T).isOpen_compl.mem_nhds miss)
  refine ⟨min δ ε,lt_min dp ep,min_le_right _ _,?_⟩
  intro w hw s hit
  by_contra outside
  exact sub (ball_subset_ball (min_le_left _ _) hw) (mem_union.mpr ⟨s,outside,hit⟩)

def patch (V : Set Site) (z : ℂ) (r : ℝ) := frontier (tileRegion V) ∩ ball z r

theorem patch_piece {V : Set Site} {z : ℂ} {r : ℝ}
    (rp : 0 < r) (near : centered z r) {w : ℂ} (hit : w ∈ patch V z r) :
    ∃ S ⊆ patch V z r, z ∈ S ∧ w ∈ S ∧ IsPreconnected S := by
  obtain ⟨contact,close⟩ := hit
  rw [frontier_tiles] at contact
  obtain ⟨s,hs,sw⟩ := mem_union.mp contact.1
  obtain ⟨t,ht,tw⟩ := mem_union.mp contact.2
  refine ⟨(tile s ∩ tile t) ∩ ball z r,?_,⟨⟨near w close s sw,near w close t tw⟩,
    mem_ball_self rp⟩,⟨⟨sw,tw⟩,close⟩,
    (((tile_convex s).inter (tile_convex t)).inter (convex_ball z r)).isPreconnected⟩
  rintro a ⟨⟨ax,ay⟩,ar⟩
  exact ⟨by rw [frontier_tiles];exact ⟨mem_union.mpr ⟨s,hs,ax⟩,mem_union.mpr ⟨t,ht,ay⟩⟩,ar⟩

theorem patch_preconnected (V : Set Site) {z : ℂ} {r : ℝ}
    (rp : 0 < r) (near : centered z r) : IsPreconnected (patch V z r) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨A,sa,za,xa,pa⟩ := patch_piece rp near hx
  obtain ⟨B,sb,zb,yb,pb⟩ := patch_piece rp near hy
  exact ⟨A ∪ B,union_subset sa sb,Or.inl xa,Or.inr yb,IsPreconnected.union z za zb pa pb⟩

theorem locallyConnected (V : Set Site) : LocallyConnectedSpace (frontier (tileRegion V)) := by
  constructor
  intro x
  constructor
  intro u
  constructor
  · intro hu
    obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨r,rp,le,near⟩ := centered_ball x.val ep
    refine ⟨ball x r,⟨isOpen_ball,mem_ball_self rp,⟨⟨x,mem_ball_self rp⟩,?_⟩⟩,
      (ball_subset_ball le).trans sub⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have eq : Subtype.val '' ball x r = patch V x.val r := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.2,hw⟩
      · rintro ⟨hz,hit⟩
        exact ⟨⟨z,hz⟩,hit,rfl⟩
    rw [eq]
    exact patch_preconnected V rp near
  · rintro ⟨s,⟨op,inside,_⟩,sub⟩
    exact mem_of_superset (op.mem_nhds inside) sub

end TileDomain
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
