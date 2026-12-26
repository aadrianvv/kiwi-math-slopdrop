import KiwiLean.R404.Dec26ExteriorTail
import KiwiLean.R398.ArmDomain
import KiwiLean.R404.TriangularArmTranslation

/-! Translate the actual finite sample, Voronoi domain and selected exterior
wiring to any chosen interior observation site. No smooth-domain or independent
copy assumption is involved. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
open Set MeasureTheory KiwiLean.R398.Arm
noncomputable section

def moved (p : Site) (S : Set Site) : Set Site := (p+·) ⁻¹' S
def movePlane (p : Site) : ℂ ≃ₜ ℂ := Homeomorph.addLeft (center p)

private theorem add_center (p x : Site) : center (p+x) = center p + center x := by
  rw [KiwiLean.R398.Arm.center,equilateral_add]; rfl

theorem moved_tile (p x : Site) (z : ℂ) : z ∈ tile x ↔ center p + z ∈ tile (p+x) := by
  constructor
  · intro h q
    obtain ⟨y,rfl⟩ : ∃ y : Site, q=p+y := ⟨-p+q, by abel⟩
    rw [add_center,add_center,dist_add_left,dist_add_left]
    exact h _
  intro h y
  have e := h (p+y)
  simpa only [add_center,dist_add_left] using e

theorem moved_region (p : Site) (S : Set Site) :
    tileRegion (moved p S) = movePlane p ⁻¹' tileRegion S := by
  rw [tileRegion,tileRegion,Homeomorph.preimage_interior]
  congr 1
  ext z
  change _ ↔ center p+z ∈ (⋃ y ∈ S, tile y)
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x,hx,w⟩
    exact ⟨p+x,hx,(moved_tile p x z).mp w⟩
  rintro ⟨y,hy,w⟩
  obtain ⟨x,rfl⟩ : ∃ x : Site, y=p+x := ⟨-p+y,by abel⟩
  exact ⟨x,hy,(moved_tile p x z).mpr w⟩

theorem moved_walk (p : Site) {S : Set Site} {x y : Site} :
    Walk (moved p S) x y ↔ Walk S (p+x) (p+y) := by
  constructor
  · intro h; exact h.add_left p (fun _ hx => hx)
  intro h
  have e := h.add_left (-p) (V:=moved p S) (fun z hz => by
    change p+(-p+z) ∈ S; rwa [←add_assoc,add_neg_cancel,zero_add])
  simpa only [←add_assoc,neg_add_cancel,zero_add] using e

theorem moved_domain {p : Site} {S : Set Site} (D : Domain S) (hp : p ∈ S) :
    Domain (moved p S) := by
  refine ⟨D.1.preimage (add_right_injective p).injOn,by simpa [moved] using hp,?_,?_⟩
  · intro x hx
    apply (moved_walk p).mpr
    rw [add_zero]
    exact (walk_reverse (D.2.2.1 p hp)).trans (D.2.2.1 _ hx)
  intro x hx r
  obtain ⟨y,path,big⟩ := D.2.2.2 (p+x) hx (r+euclideanRadius p)
  obtain ⟨v,rfl⟩ : ∃ v : Site,y=p+v := ⟨-p+y,by abel⟩
  refine ⟨v,(moved_walk p (S:=Sᶜ)).mpr path,?_⟩
  have le : euclideanRadius (p+v) ≤ euclideanRadius p + euclideanRadius v := by
    exact (congrArg norm (equilateral_add p v)).le.trans (norm_add_le _ _)
  linarith

theorem moved_wire (p : Site) (V W : Set Site) (ω : Config) :
    wire (openSites (shiftConfig p ω) ∩ moved p V) (moved p W) =
    moved p (wire (openSites ω ∩ V) W) := by
  ext x
  constructor
  · rintro ⟨s,hs,path⟩
    exact ⟨p+s,hs,(moved_walk p (S:=(openSites ω ∩ V) ∪ W)).mp path⟩
  rintro ⟨s,hs,path⟩
  obtain ⟨t,rfl⟩ : ∃ t : Site,s=p+t := ⟨-p+s,by abel⟩
  exact ⟨t,hs,(moved_walk p).mpr path⟩

/-- Exact probability transport for arbitrary joint finite experiments reading
the original coloring, not only their individual marginals. -/
theorem move_law (p : Site) {E : Set Config} (me : MeasurableSet E) :
    (siteLaw critical).real (shiftConfig p ⁻¹' E) = (siteLaw critical).real E :=
  (measurePreserving_shiftConfig critical p).measureReal_preimage me.nullMeasurableSet

#print axioms moved_region
#print axioms moved_domain
#print axioms moved_wire
#print axioms move_law
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

