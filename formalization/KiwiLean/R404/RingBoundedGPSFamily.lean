import KiwiLean.R404.RingBoundedGPS
/-! One bounded observation domain contains the entire compactly supported
finite family of global native chart tests, with room to spare. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set GPSPlane GPSQuad
theorem finite_room {Q:Type*}(f:Q→Quad GPSPlane.Plane)(S:Finset Q):∃m:ℕ,0<m ∧ ∀q∈S,
    range (embeddedTest (f q)).val ⊆ Metric.ball 0 (m:ℝ):=by
 classical
 let U:=⋃i:S,range (embeddedTest (f i.val)).val
 have cu:IsCompact U:=isCompact_iUnion (fun i:S=> isCompact_range (embeddedTest (f i.val)).val.continuous)
 obtain ⟨r,rr⟩:=cu.isBounded.subset_ball (0:GPSPlane.Plane)
 obtain ⟨n,hn⟩:=exists_nat_gt (max r 0)
 refine ⟨n,by exact_mod_cast (lt_of_le_of_lt (le_max_right r 0) hn),?_⟩
 intro q hq
 exact (subset_iUnion (fun i:S=>range (embeddedTest (f i.val)).val) (⟨q,hq⟩:S)).trans
   (rr.trans (Metric.ball_subset_ball (le_trans (le_max_left r 0) hn.le)))
#print axioms finite_room
end KiwiLean.R404.Triangular.GPSRoom

