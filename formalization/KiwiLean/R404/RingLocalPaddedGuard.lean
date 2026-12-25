import KiwiLean.R404.RingCroppedRoom
/-! An actual OPEN hit in one bounded original GPS room, between a hard
native crossing and an easier one. No continuity of the individual hard
quad event or boundary-zero assumption is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSRoom
open Set GPSPlane GPSQuad GPSBoundary MeasureTheory
def guardedHit (m:ℕ)(q:Quad GPSPlane.Plane) : Set (Room m):=
 (toRoom m).symm ⁻¹' GPSHereditary.hit ((Subtype.val:DTest m→_) ⁻¹' boundaryGuard q)
theorem guardedHit_open (m:ℕ)(q:Quad GPSPlane.Plane):IsOpen (guardedHit m q):=
 (GPSHereditary.isOpen_hit ((boundaryGuard_open q).preimage continuous_subtype_val)).preimage (toRoom m).symm.continuous
theorem hard_implies_guard {m:ℕ}{easy hard:Quad GPSPlane.Plane}(ord:Robust easy hard)
  (ins:range (embeddedTest hard).val ⊆Metric.ball 0 (m:ℝ)):
  bit (⟨fromChart hard,ins⟩:DTest m)⊆guardedHit m easy:=
 fun _ h=>⟨⟨fromChart hard,ins⟩,(boundaryGuard_iff _ _).mpr (hardGuard_chart ord),h⟩
theorem clipped_tiles_subset (m n:ℕ)(w:Config):
    (⋃z∈openSites (clip m n w),tile (n+1:ℕ) z) ⊆ ⋃z∈openSites w,tile (n+1:ℕ) z:=by
 intro x hx
 simp only [mem_iUnion] at hx ⊢
 obtain ⟨z,op,site⟩:=hx
 refine ⟨z,?_,site⟩
 change clip m n w z = true at op
 by_cases h:GPSPlane.scaled (n+1:ℕ) z∈Metric.ball 0 (m:ℝ)
 · change w z=true
   simpa only [clip,ite_eq_left h] using op
 simp only [clip,ite_eq_right h,Bool.false_eq_true] at op
theorem guard_implies_full {m n:ℕ}{q:Quad GPSPlane.Plane}{w:Config}
    (h:recorded m n w∈guardedHit m q):
    q∈(GPSPlane.encode (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) w).crossed:=by
 change (toRoom m).symm ((toRoom m) (roomRead m n (clip m n w))) ∈ GPSHereditary.hit _ at h
 rw [(toRoom m).symm_apply_apply] at h
 obtain ⟨F,guard,read⟩:=h
 obtain ⟨K,hk,con,sub,banks⟩:=hardGuard_pull ((boundaryGuard_iff q F.val).mp guard)
   (show embeddedCrossed (tiles (tile (n+1:ℕ)) (clip m n w)) F.val.raw from read)
 exact ⟨K,hk,con,fun x hx=>⟨(sub hx).1,clipped_tiles_subset m n w (sub hx).2⟩,banks⟩
#print axioms hard_implies_guard
#print axioms guard_implies_full
end KiwiLean.R404.Triangular.GPSRoom
