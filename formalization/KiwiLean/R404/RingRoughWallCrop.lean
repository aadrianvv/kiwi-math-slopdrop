import KiwiLean.R404.RingRoughWallPoint

/-! The terminal labels can be restricted to the domain before any
price hypothesis. Arbitrarily isolated ends and large overlaps then
cost no input prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {H : Probe} {p q : Tile} {L : Lines}

def Probe.crop (H : Probe) : Probe :=
  {H with P := clip H.P H.D, Q := clip H.Q H.D}

theorem Probe.crop_exact (H : Probe) : H.crop.read = H.read := by
  ext n ω
  simp only [Probe.crop,Probe.read,Probe.test,sites_clip]
  exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨x,hx.1,y,hy.1,w⟩,
    fun ⟨x,hx,y,hy,w⟩ => ⟨x,⟨hx,w.1.1⟩,y,⟨hy,w.target_mem.1⟩,w⟩⟩

theorem Coherent.crop (h : Coherent L H) : Coherent L H.crop :=
  ⟨h.1,h.2.1.clip h.1,h.2.2.clip h.1⟩

def Active (H : Probe) (p q : Tile) :=
  ¬Overlap H p q ∧ ¬Tiny H p q ∧ ¬Tiny H q p

def selected (S : Set Probe) : Set Signal :=
  {E | ∃ H ∈ S, ∃ p ∈ H.crop.P, ∃ q ∈ H.crop.Q, Active H.crop p q ∧ H.crop.vote p q = E}

theorem vote_measurable (H : Probe) (p q : Tile) (n : ℕ) :
    MeasurableSet (H.vote p q n) := by
  unfold Probe.vote
  split
  · exact H.measurable p q n
  exact (H.measurable p q n).compl

theorem adjoin_selected {S : Set Probe} (mem : H ∈ S) : Adjoin (selected S) H.read := by
  rw [← H.crop_exact,H.crop.split]
  apply split_paths
  simp only [Finset.mem_image,Finset.mem_product]
  rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
  have ok : Adjoin (selected S) (H.crop.vote p q) := by
    by_cases hit : Overlap H.crop p q
    · exact hit.adjoin
    by_cases thin : Tiny H.crop p q ∨ Tiny H.crop q p
    · exact tiny_adjoin thin
    exact basic ⟨H,mem,p,hp,q,hq,⟨hit,not_or.mp thin⟩,rfl⟩ (vote_measurable _ _ _)
  unfold Probe.vote at ok
  split at ok
  · exact ok
  simpa only [compl_compl] using ok.neg

theorem selected_angular {M : PortalCutoff}
    (prices : PositivePrices (selected (portals (fun _ => 0) M ∪ panels))) :
    IntegerPathPrices := by
  refine ⟨M,transfer prices ?_⟩
  rintro E (he|he)
  · obtain ⟨H,hH,rfl⟩ := read_portals _ _ he
    exact adjoin_selected (.inl hH)
  obtain ⟨H,hH,rfl⟩ := read_panels he
  exact adjoin_selected (.inr hH)

#print axioms adjoin_selected
#print axioms selected_angular
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
