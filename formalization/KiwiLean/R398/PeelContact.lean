import KiwiLean.R398.PeelUnicoherent
import KiwiLean.R398.PeelDomains
import KiwiLean.R398.PeelMidpoint

/-!
# There is one nondegenerate replacement contact

The intersection with the deleted tile is a proper connected closed
part of the retained boundary. Connectedness is obtained from the
disk chart of the rejoined domain, not assumed as a local rule. The
contact lies in both closed tiles along a positive-length segment.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy
open scoped Topology
noncomputable section

def contact (V : Set Site) (p : Site) := unionTiles (keep V p) ∩ tile p

theorem rejoin_tiles (V : Set Site) (p : Site) :
    unionTiles (rejoin V p) = unionTiles (keep V p) ∪ tile p := by
  ext z
  simp only [mem_union,rejoin,mem_insert_iff,Set.mem_union]
  constructor
  · rintro ⟨x,rfl|h,t⟩
    · exact Or.inr t
    · exact Or.inl ⟨x,h,t⟩
  · rintro (⟨x,h,t⟩|t)
    · exact ⟨x,Or.inr h,t⟩
    · exact ⟨p,Or.inl rfl,t⟩

theorem DiskMap.closed_connected {V : Set Site} (D : DiskMap V) :
    IsPreconnected (unionTiles V) := by
  have eq : unionTiles V = D.map '' closedBall 0 1 := by
    rw [← closure_tiles]
    exact Subset.antisymm (fun z hz => ⟨D.project z,D.project_closure hz,D.right hz⟩)
      (image_subset_iff.mpr D.map_closure)
  rw [eq]
  have cont := D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  exact (convex_closedBall _ _).isPreconnected.image _ cont

theorem contact_connected {V : Set Site} {p : Site} (W : DiskMap (keep V p))
    (J : DiskMap (rejoin V p)) : IsPreconnected (contact V p) := by
  have lift := J.closed_lift
  rw [closure_tiles,rejoin_tiles] at lift
  exact lift.unicoherent (closed_all _) (tile_closed _) W.closed_connected
    (tile_convex _).isPreconnected

theorem contact_frontier (V : Set Site) (p : Site) :
    contact V p = frontier (tileRegion (keep V p)) ∩ tile p := by
  rw [frontier_tiles]
  refine Subset.antisymm (fun z h => ⟨⟨h.1,?_⟩,h.2⟩) (fun z h => ⟨h.1.1,h.2⟩)
  exact mem_union.mpr ⟨p,fun k => (keep_mem k).2 rfl,h.2⟩

theorem contact_nontrivial {V : Set Site} {p : Site} (D : Domain V)
    (hp : p ∈ V) (ne : (0:Site) ≠ p) :
    ∃ x ∈ keep V p, adjacent x p ∧
      middle x p ∈ contact V p ∧ transverse x p ∈ contact V p ∧
      dist (transverse x p) (middle x p) = 1/16 := by
  obtain ⟨x,hx,e⟩ := reach_removed D hp ne
  exact ⟨x,hx,e,⟨mem_union.mpr ⟨x,hx,middle_tile e⟩,
    by rw [middle_swap];exact middle_tile (adjacent_symm e)⟩,
    ⟨mem_union.mpr ⟨x,hx,(transverse_mem e).1⟩,(transverse_mem e).2⟩,transverse_dist e⟩

theorem edge_frontier {V : Set Site} {x y : Site} (hx : x ∈ V) (hy : y ∉ V)
    (e : adjacent x y) : middle x y ∈ frontier (tileRegion V) := by
  rw [frontier_tiles]
  exact ⟨mem_union.mpr ⟨x,hx,middle_tile e⟩,mem_union.mpr
    ⟨y,hy,by rw [middle_swap];exact middle_tile (adjacent_symm e)⟩⟩

theorem contact_proper {V : Set Site} {p : Site} (D : Domain (keep V p)) :
    ∃ z ∈ frontier (tileRegion (keep V p)), z ∉ tile p := by
  classical
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image D.1.toFinset
    (fun z => |z.1-p.1|) ⟨0,D.1.mem_toFinset.mpr D.2.1⟩
  have h := D.1.mem_toFinset.mp hx
  obtain ⟨y,e,gt⟩ := farther p x
  have hy : y ∉ keep V p := fun inV => gt.not_ge (maximal y (D.1.mem_toFinset.mpr inV))
  refine ⟨middle x y,edge_frontier h hy e,?_⟩
  intro hit
  rcases middle_only e hit with eq|eq
  · exact (keep_mem h).2 eq.symm
  · rw [← eq,sub_self,abs_zero] at gt
    exact gt.not_ge (abs_nonneg _)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
