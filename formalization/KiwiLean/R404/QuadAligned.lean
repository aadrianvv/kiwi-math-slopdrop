import KiwiLean.R404.QuadSlit

/-! A horizontal crossing on a translated board is precisely
the chart event when its arc tiles coincide with the two shores.
This criterion uses only the domains and marked sites. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open RectangleCrossing

structure Aligned (s : ℕ) (B : Set Site) (c : Site) (Q : Quad) : Prop where
  inside : B ⊆ attachmentRectangle s
  tiles : ∀ x, x ∈ Q.sites ↔ c+x ∈ B
  west : ∀ x ∈ Q.sites, x ∈ Q.source ↔ (c+x).1 = (s:ℤ)
  east : ∀ x ∈ Q.sites, x ∈ Q.target ↔ (c+x).1 = 2*(s:ℤ)

variable {s : ℕ} {B : Set Site} {c : Site} {Q : Quad}

theorem Aligned.event_eq (align : Aligned s B c Q) (sp : 0 < s) :
    horizontal s B = shiftConfig c ⁻¹' Q.event := by
  ext ω
  constructor
  · rintro ⟨r,fit,all⟩
    have path := r.vertices_connected (x:=r.path 0) ⟨0,rfl⟩
      (show r.path (Fin.last (r.length+1)) ∈ r.vertices from ⟨_,rfl⟩)
    have back (x) (hx : x ∈ r.vertices) : -c+x ∈ openSites (shiftConfig c ω) ∩ Q.sites := by
      change shiftConfig c ω (-c+x) = true ∧ _
      rw [shiftConfig,align.tiles,add_neg_cancel_left]
      exact ⟨all hx,fit hx⟩
    have p := path.add_left (-c) back
    refine ⟨_,(align.west _ p.1.2).mpr ?_,_,(align.east _ p.target_mem.2).mpr ?_,p⟩
    · rw [add_neg_cancel_left];exact r.left
    rw [add_neg_cancel_left];exact r.right
  rintro ⟨x,hx,y,hy,path⟩
  have p := path.add_left c (V:=openSites ω ∩ B)
    (fun u m => ⟨m.1,(align.tiles u).mp m.2⟩)
  obtain ⟨r,v⟩ := exists_vertices_subset_of_walk (inter_subset_right.trans align.inside) sp
    ((align.west x path.1.2).mp hx) ((align.east y path.target_mem.2).mp hy) p
  exact ⟨r,fun _ m => (v m).2,fun _ m => (v m).1⟩

theorem Aligned.price (align : Aligned s B c Q) (sp : 0 < s) :
    (siteLaw critical).real (horizontal s B) = Q.prob := by
  rw [align.event_eq sp,(measurePreserving_shiftConfig critical _).measureReal_preimage
    Q.measurable_event.nullMeasurableSet]
  rfl

#print axioms Aligned.price

end
end KiwiLean.R404.Triangular.QuadLimit
