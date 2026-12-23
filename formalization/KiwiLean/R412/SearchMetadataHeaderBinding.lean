import KiwiLean.R412.SearchMetadataHeaders
import KiwiLean.R412.SearchMetadataSnapshotBudget
/-! Bind the header machine to the *actual* point and complete label list
in the once-per-record preflight. The supported-label sublist may be very
different, and is not used in the encoded width. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {X I:Type}
def readHeaders (h i D:ℕ) (xs:List X) (all:List I): Headers×ℕ :=
  let m:=wireLength xs;let l:=wireLength all;let v:=headers h i m.1 D l.1
  (v.1,m.2+l.2+v.2+4)
namespace PriceCase
variable {h k:ℕ} (a:PriceCase h k)
abbrev preflightHead:=readHeaders h a.z.2.key.level.val a.z.1.val a.cache.points.1 a.cache.labels.1
theorem completeLabelCount : a.cache.labels.1.length=Fintype.card a.w.Label := by
  let L:=a.w.labelList a.z.2.key.standardWords
  have E:a.cache.labels.1=L:=a.cache.label_eq.trans (List.nodup_dedup _).dedup
  rw [E]
  exact listing_size L (a.w.label_cover List.mem_finRange) (List.nodup_dedup _)
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
theorem preflightHead_actual [Nonempty a.z.2.key.Cells] :
    let C:=a.w.toCode p scr a.o List.mem_finRange;let u:=a.preflightHead.1
    u.j=C.j ∧ u.l=C.l ∧ u.w=C.w ∧ u.N=C.N ∧ u.bits=C.bits := by
  let b:=a.z.2.key;let n:=Shape.PreparedRow.count (b:=b) (X:=Fin a.n)
  have Z:=headerCalc_val h b.level.val (lit (A:=Unit) n) (lit a.z.1.val) (lit (Fintype.card a.w.Label)) ()
  change let v:=(headers h b.level.val (wireLength a.cache.points.1).1 a.z.1.val (wireLength a.cache.labels.1).1).1
         v.j=_ ∧ v.l=_ ∧ v.w=_ ∧ v.N=_ ∧ v.bits=_
  rw [(wireLength_eq _).1,(wireLength_eq _).1,a.completeLabelCount,show a.cache.points.1.length=n from a.size_m]
  simpa only [Shape.PreparedRow.rawWidth,Shape.PreparedRow.TreeId,Fintype.card_fin] using Z
theorem allHeaderGrowth (h:ℕ) : ∃j,∀ (b:Shape h) m D L,let u:=headers h b.level.val m D L
    u.1.j+u.1.l+u.1.w+u.1.N+u.1.bits+u.2≤(m+D+L+2)^j := by
  classical
  choose f H using fun b:Shape h=>headers_growth h b.level.val
  exact ⟨Finset.univ.sup f,fun b m D L=>(H b m D L).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ _)))⟩
theorem preflightHead_growth : Grow (fun a:PriceCase h k=>let u:=a.preflightHead
    u.1.j+u.1.l+u.1.w+u.1.N+u.1.bits+u.2) := by
  obtain ⟨j,J⟩:=allHeaderGrowth h
  have M:=@growM h k;have D:Grow (fun a:PriceCase h k=>a.z.1.val):=((VisitGrowth.const 4).mul growN).mono (fun a=>a.exponent_distortion)
  have L:Grow (fun a:PriceCase h k=>a.cache.labels.1.length):=growGround.2.1.mono fun _=>Nat.le_add_right ..
  have Z:Grow (fun a:PriceCase h k=>(a.m+a.z.1.val+a.cache.labels.1.length+2)^j+
        (3*a.m+1)+(3*a.cache.labels.1.length+1)+4):=by unfold Grow;meter_poly
  apply Z.mono
  intro a;let f:=headers h a.z.2.key.level.val a.m a.z.1.val a.cache.labels.1.length
  have A:=J a.z.2.key a.m a.z.1.val a.cache.labels.1.length
  simp only [preflightHead,readHeaders,(wireLength_eq _).1,(wireLength_eq _).2]
  change f.1.j+f.1.l+f.1.w+f.1.N+f.1.bits+((3*a.m+1)+(3*a.cache.labels.1.length+1)+f.2+4)≤_
  change f.1.j+f.1.l+f.1.w+f.1.N+f.1.bits+f.2≤_ at A;omega
#print axioms preflightHead_actual
#print axioms preflightHead_growth
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
