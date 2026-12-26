import KiwiLean.R404.RingRoughRailEnclose
import KiwiLean.R404.RingRoughRailInduct

/-! Every angular query needed by the disk proof admits a countable
family of simple terminal observations. The file imposes no extra
uniformity over radii, windows or seam placements. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem accessible_vote (charts : DomainCharts)
    {H : Probe} {L : Lines} {p q : Tile} (zero : H.z = fun _ => 0)
    (canon : Canonical H.D) (old : AlignedSet L H.D)
    (a : Aligned L p) (b : Aligned L q)
    (lp : Live p) (lq : Live q) (mp : Long p) (mq : Long q) (far : Remote p q)
    (sub : ∀ n, (p n).sites ⊆ sites H.D n ∧ (q n).sites ⊆ sites H.D n) :
    Accessible (H.vote p q) := by
  obtain ⟨c,cp,h⟩ := surrounds (insert p (insert q H.D))
  simp only [Bounds,Finset.forall_mem_insert] at h
  have bounds : Bounds H.D c := h.2.2
  have left := a.tip old lp mp (fun n => (sub n).1) h.1
  have right := b.tip old lq mq (fun n => (sub n).2) h.2.1
  have full := accessible_passage charts canon (bounds.regular old.rated cp) left right far H.b
  have eq : H.part p q =ᶠ[atTop] passage H.D (surround c) p q H.b := by
    filter_upwards [bounds.slab old.rated] with n he
    simp only [Probe.part,Probe.test,zero,zero_shift,preimage_id,passage,he,sameColour_sites]
    rfl
  have pass := Accessible.congr eq full
  unfold Probe.vote
  split
  · exact pass
  exact pass.neg

theorem required_accessible (charts : DomainCharts) {M : PortalCutoff} {E : Signal}
    (mem : E ∈ required M) : Accessible E := by
  obtain ⟨H,⟨yes,small⟩,p,hp,q,hq,⟨_,one,two⟩,rfl⟩ := mem
  have shape : Punched H := yes.elim portal_punched panel_punched
  have canon : Canonical H.D := yes.elim canonical_portals canonical_panels
  obtain ⟨d,h⟩ := yes.elim coherent_portals coherent_panels
  have a := h.crop.2.1 p hp
  have b := h.crop.2.2 q hq
  have lp := a.live one
  have lq := b.live two
  have gap : Remote p q := by
    rcases yes with hr | hs
    · exact portal_remote hr hp hq
    rcases a.gap b lp lq with far|close
    · exact far
    simp only [panels,mem_iUnion,mem_range] at hs
    obtain ⟨k,i,clear,T,j,rfl⟩ := hs
    exact (small (near_panel clear T j hp hq close)).elim
  exact accessible_vote charts shape.1 canon h.1 a b lp lq
    (gap.long a lp one) (gap.symm.long b lq two) gap
    (fun n => ⟨fun _ hx => (cropped hp n hx).2,fun _ hy => (cropped hq n hy).2⟩)

theorem required_measurable {M : PortalCutoff} {E : Signal} (mem : E ∈ required M)
    (n : ℕ) : MeasurableSet (E n) := by
  obtain ⟨H,_,p,_,q,_,_,rfl⟩ := mem
  unfold Probe.vote
  split
  · exact H.crop.measurable p q n
  exact (H.crop.measurable p q n).compl

#print axioms required_accessible
#print axioms required_measurable
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
