import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchMetadataFlags
import KiwiLean.R412.SearchStaticSourceBudgets
/-! Read the actual ordered forest labels at the final bucket checker.
A label's mass is never looked up from a mathematical set; the materialized
active list is duplicate-free, its incidence bit is a physical cell,
and its designated terminal vertex is the original stored name field. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "IMG" => (snapshot a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits).1
abbrev atSource (i:a.w.Label):=(i.2.2,a.d+3)
def readMass (q:Fraction):Fraction×ℕ:=(q,q.width+3)
theorem labelCells_for_buckets [Nonempty a.z.2.key.Cells] :
    let C:=a.w.toCode p scr a.o List.mem_finRange
    (IMG).labels.active.Nodup ∧ (∀i,i∈(IMG).labels.active↔i∈C.scales.labels.labels) ∧
    (∀ i x,(flagRead (IMG).labels.point a.d (i,x)).1=true↔x∈C.scales.labels.points i) ∧
    (∀i,(readMass (IMG).density).1.read=C.scales.labels.mass i) ∧
    (readMass (IMG).density).1.valid ∧ (∀i,(a.atSource i).1=C.chart.label i) ∧
    ∀j,(dyadicWire j.2.val).1.read=C.chart.width j := by
  let T:=a.w.write a.z.2.key.standardWords a.o
  have P:=snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits a.G a.graph a.conn a.two a.trees
  have Q:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits a.G a.graph a.conn a.two a.trees
  have U:T.labels.Nodup:=List.Nodup.filter _ (List.nodup_dedup _)
  have V:0<a.m:=(by decide:0<2).trans_le (a.two.trans a.sizes.1)
  exact ⟨by rw [P.1];exact U,fun i=>by change i∈(IMG).labels.active↔i∈T.labels.toFinset;rw [P.1,List.mem_toFinset],
    P.2.2,Q.1,(massWire_spec _ V).2.1,fun _=>rfl,a.w.metadata_width scr⟩
theorem labelCells_fees (i:a.w.Label) (x:a.z.2.key.Points (X:=Fin a.n)):
    (flagRead (IMG).labels.point a.d (i,x)).2≤(3*(a.cache.labels.1.length*a.m)+1)*(a.d+1)+3 ∧
    (readMass (IMG).density).1.width≤a.m*a.m+1 ∧ (readMass (IMG).density).2≤a.m*a.m+4 ∧
    (a.atSource i).2≤a.d+3 := by
  have L:(IMG).labels.point.length=a.cache.labels.1.length*a.m:=by
    change (pairFlagCells a.cache.labels.1 a.cache.points.1 _ a.d).1.length=_
    simp only [pairFlagCells,flagCells,wholeList_val,crossRecords_val,List.length_map,List.length_product]
  have F:=flagRead_fee (IMG).labels.point a.d (i,x);rw [L] at F
  have V:0<a.m:=(by decide:0<2).trans_le (a.two.trans a.sizes.1)
  have W:(IMG).density.width≤a.m*a.m+1:=(massWire_spec _ V).2.2.1
  exact ⟨F,W,by change (IMG).density.width+3≤_;omega,le_rfl⟩
#print axioms labelCells_for_buckets
#print axioms labelCells_fees
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
