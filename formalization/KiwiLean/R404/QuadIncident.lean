import KiwiLean.R404.QuadDilation
import KiwiLean.R404.QuadSegment

/-! A physical mark criterion for convergence of a single
integer segment observation. The source and target are checked on
sites, so changing the center of the chart has no effect. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

open KiwiLean.R398.Arm.Transform.Stop Cardy

structure Incident (D P Q : Rect) (n : ℕ) (c : Site) (T : Quad) : Prop where
  sites : ∀ x, x ∈ T.sites ↔ c+x ∈ (stretch D n).sites
  first : ∀ x ∈ T.sites, x ∈ T.source ↔ c+x ∈ (stretch P n).sites
  last : ∀ x ∈ T.sites, x ∈ T.target ↔ c+x ∈ (stretch Q n).sites

variable {D P Q : Rect} {n : ℕ} {c : Site} {T : Quad}

theorem Incident.event (h : Incident D P Q n c T) :
    link D P Q true n = shiftConfig c ⁻¹' T.event := by
  ext ω
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    have old := w.add_left (-c) (V:=openSites (shiftConfig c ω) ∩ T.sites) (by
      rintro u ⟨m,e⟩
      change ω (c+(-c+u)) = true ∧ _
      rw [h.sites,add_neg_cancel_left]
      exact ⟨e,m⟩)
    refine ⟨_,(h.first _ old.1.2).mpr ?_,_,(h.last _ old.target_mem.2).mpr ?_,old⟩
    · rwa [add_neg_cancel_left]
    rwa [add_neg_cancel_left]
  rintro ⟨x,hx,y,hy,w⟩
  exact ⟨_,(h.first _ w.1.2).mp hx,_,(h.last _ w.target_mem.2).mp hy,
    w.add_left c (fun u m => ⟨(h.sites u).mp m.2,m.1⟩)⟩

theorem Incident.price (h : Incident D P Q n c T) : mass (link D P Q true n) = T.prob := by
  rw [mass,h.event,(measurePreserving_shiftConfig critical _).measureReal_preimage
    T.measurable_event.nullMeasurableSet]
  rfl

#print axioms Incident.price

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
