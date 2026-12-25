import KiwiLean.R404.RingRimSupportChart
/-! # Exact, not merely Hausdorff, boundary attachment of a protected convex-cap arc
Anywhere that the requested observation cap agrees with a piece of the closed
unit disk, the native lattice hull agrees in the normalized chart, both in the
interior and on all true exposed edge midpoints on that patch. Thus rough fjords
of the ambient board do not introduce new terminal marks there. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Metric Complex KiwiLean.R404.Triangular
theorem cap_tiles_map_covers {V:Set Site} (D:DiskMap V) {E:Set ℂ} (unit:E⊆closedBall (0:ℂ) 1) :
    D.map '' E⊆unionTiles (capTiles D E) := by
  rintro w ⟨z,hz,rfl⟩
  have v:=D.map_closure (unit hz)
  rw [closure_tiles] at v
  obtain ⟨x,vx,t⟩:=mem_union.mp v
  exact mem_union.mpr ⟨x,source_subset_roomHull _ ⟨vx,_,⟨z,hz,rfl⟩,t⟩,t⟩
theorem exact_chart_rim_patch {V:Set Site} (D:DiskMap V) (dom:Domain V) {E U:Set ℂ}
    (unit:E⊆closedBall (0:ℂ) 1) (op:IsOpen U) (covers:U∩closedBall 0 1⊆E) :
    (U∩D.project '' tileRegion (capTiles D E)=U∩ball (0:ℂ) 1) ∧
    ∀ A⊆D.map '' (U∩closedBall 0 1),roomBank (capTiles D E) A=roomBank V A := by
  have incl:capTiles D E⊆V:=roomHull_inside dom inter_subset_left
  have sub:unionTiles (capTiles D E)⊆unionTiles V:=by
    rintro z w;obtain ⟨x,hx,t⟩:=mem_union.mp w;exact mem_union.mpr ⟨_,incl hx,t⟩
  have inside:tileRegion (capTiles D E)⊆tileRegion V:=interior_mono sub
  have keep:tileRegion V∩D.project ⁻¹' U⊆tileRegion (capTiles D E):=by
    apply interior_maximal _ (D.back.1.continuousOn.isOpen_inter_preimage isOpen_interior op)
    intro w h
    have e:D.project w∈E:=covers ⟨h.2,ball_subset_closedBall (D.onto h.1)⟩
    exact cap_tiles_map_covers D unit ⟨D.project w,e,D.right (subset_closure h.1)⟩
  constructor
  · ext z
    constructor
    · rintro ⟨zu,w,m,rfl⟩;exact ⟨zu,D.onto (inside m)⟩
    rintro ⟨zu,zd⟩
    have inverse:=D.left (ball_subset_closedBall zd)
    exact ⟨zu,D.map z,keep ⟨D.into zd,by change D.project (D.map z)∈U;rwa [inverse]⟩,inverse⟩
  intro A hA
  exact reusable_room_bank (source_subset_roomHull _) incl (hA.trans (image_mono covers))
#print axioms exact_chart_rim_patch
end KiwiLean.R398.Arm.Transform.Stop.Peel
