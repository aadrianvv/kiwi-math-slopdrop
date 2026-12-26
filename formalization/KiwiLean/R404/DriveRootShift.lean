import KiwiLean.R404.DriveArcMean
import KiwiLean.R404.TriangularArmTranslation

/-! Translation of finite tile domains. The root may be any site in
the given domain. The lattice translation also transports exposed
corners and the full physical wired cluster. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric Boundary
namespace Recenter

open SC.Grid
variable {U W : Set Site} {c x y : Site} {z : ℂ}

def shift (U : Set Site) (c : Site) := {x | c+x ∈ U}

theorem shift_walk {p q : Site} (w : Walk U (c+p) (c+q)) : Walk (shift U c) p q := by
  simpa only [neg_add_cancel_left] using w.add_left (-c) (V:=shift U c)
    (fun u hu => by rwa [shift,mem_ofPred_eq,add_neg_cancel_left])

theorem domain (dom : Domain U) (m : c ∈ U) : Domain (shift U c) := by
  refine ⟨dom.1.preimage (add_right_injective c).injOn,by rwa [shift,mem_ofPred_eq,add_zero],?_,?_⟩
  · intro p hp
    apply shift_walk
    rw [add_zero]
    exact (walk_reverse (dom.2.2.1 c m)).trans (dom.2.2.1 _ hp)
  intro p out R
  obtain ⟨q,hq,big⟩ := dom.2.2.2 (c+p) out (R + euclideanRadius c)
  refine ⟨-c+q,shift_walk (U:=Uᶜ) (by rwa [add_neg_cancel_left]),?_⟩
  have bound := norm_add_le (center c) (center (-c+q))
  rw [← center_add,add_neg_cancel_left,center_norm,center_norm,center_norm] at bound
  linarith

theorem tile_iff : z ∈ tile x ↔ center c + z ∈ tile (c+x) := by
  constructor
  · intro mem y
    have e := mem (-c+y)
    simpa only [← center_add,add_neg_cancel_left] using
      (show dist (center c+z) (center c+center x) ≤ dist (center c+z) (center c+center (-c+y)) by
        rwa [dist_add_left,dist_add_left])
  intro mem y
  simpa only [center_add,dist_add_left] using mem (c+y)

theorem shift_tiles : z ∈ tileRegion (shift U c) ↔ center c+z ∈ tileRegion U := by
  have eq : unionTiles (shift U c) = (fun w => center c+w) ⁻¹' unionTiles U := by
    ext w
    constructor
    · intro mem
      obtain ⟨p,hp,t⟩ := mem_union.mp mem
      exact mem_union.mpr ⟨_,hp,(tile_iff (c:=c)).mp t⟩
    intro mem
    obtain ⟨p,hp,t⟩ := mem_union.mp mem
    refine mem_union.mpr ⟨-c+p,by rwa [shift,mem_ofPred_eq,add_neg_cancel_left],?_⟩
    apply (tile_iff (c:=c)).mpr
    rwa [add_neg_cancel_left]
  change z ∈ interior (unionTiles (shift U c)) ↔ center c+z ∈ interior (unionTiles U)
  rw [eq]
  exact Set.ext_iff.mp (Homeomorph.preimage_interior (Homeomorph.addLeft (center c))
    (unionTiles U)).symm z

theorem middle_shift (c x y : Site) : middle (c+x) (c+y) = center c + middle x y := by
  rw [middle,middle,center_add,center_add]
  ring

theorem corner_shift (corner : Corner (center c+z)) : Corner z := by
  intro i j
  obtain ⟨u,h,k,m⟩ := corner (c+i) (c+j)
  refine ⟨-c+u,?_,?_,(tile_iff (c:=c)).mpr (by rwa [add_neg_cancel_left])⟩
  · exact fun e => h (by rw [← e,add_neg_cancel_left])
  exact fun e => k (by rw [← e,add_neg_cancel_left])

theorem exposed (e : Exposed (shift U c) x y) : Exposed U (c+x) (c+y) :=
  ⟨e.inside,e.outside,(adjacent_add_left_iff _ _ _).mpr e.adj⟩

theorem wired {ω : Config} :
    x ∈ future (shift U c) (shift W c) (shiftConfig c ω) ↔ c+x ∈ future U W ω := by
  constructor
  · rintro ⟨p,hp,path⟩
    exact ⟨c+p,hp,path.add_left c (fun _ m => m)⟩
  rintro ⟨p,hp,path⟩
  refine ⟨-c+p,by rwa [shift,mem_ofPred_eq,add_neg_cancel_left],?_⟩
  exact shift_walk (U:=(openSites ω ∩ U) ∪ W) (by rwa [add_neg_cancel_left])

#print axioms shift_tiles
#print axioms wired

end Recenter

end
end KiwiLean.R404.Triangular.Drive
