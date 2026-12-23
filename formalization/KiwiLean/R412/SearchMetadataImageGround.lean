import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchMetadataPhysicalRails
import KiwiLean.R412.SearchMetadataBlueWire
/-! Bind the actual immutable image to all later callbacks, without
rebuilding any list per query. All properties continue to hold for a
geometrically bad but syntactically accepted row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter BitWork BoardMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n))
    (w:z.2.key.PreparedRow (edgeVal (rowEdge rows)) (List.finRange n) (clues o z.2) z.1.val)
    (t:TagTable z.2.key n) (base:z.2.key.Palette) (tag:∀x,(readTagAt z.2.key t base x).1=w.tag x)
    (k:ℕ) (cap:w.GroundCaps (readNameCounts rows o z w t base tag) k)
    (p:Placement H z.2.key) (scr:z.2.key.Script) (hits:List (SerialHit h (Fin n)))
set_option quotPrecheck false
local notation "IMG" => (snapshot rows o z w t base tag k cap p scr hits).1
local notation "q" => readNameCounts rows o z w t base tag
local notation "cached" => w.groundCache q k cap
/- Literal source tree, canonical metric/plan and allocation data. No
successful LP point or random sample is needed. -/
variable (G:SimpleGraph (Fin n)) (hg:Represents (edgeVal (rowEdge rows)) G) (hc:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
include hg hc hn F in
theorem snapshot_source_eq :
    (IMG).source=(Shape.PreparedRow.rowBank (b:=z.2.key) (c:=clues o z.2)
       (g:=edgeVal (rowEdge rows)) (xs:=List.finRange n) o).source.1 :=
  (fromTreePayload_exact rows o z hits (Executable.stock h).shape.length k G hg hc hn F).1
theorem snapshot_aux_list :
    (IMG).guards.aux=(IMG).points.filter (fun x=>x.isRight) :=
  flagList_val (fun x:z.2.key.Points (X:=Fin n)=>(x.isRight,2)) k (IMG).points
theorem snapshot_core_lists [Nonempty z.2.key.Cells] :
    let C:=w.toCode p scr o List.mem_finRange
    C.scales.vertices=(IMG).points ∧ z.2.key.standardWords.edges=C.print.edges ∧
    (physicalRange scr.1.val).1=C.print.picks ∧ C.print.size=n ∧ C.chart.extras=Fintype.card z.2.key.Nodes ∧
    (IMG).guards.aux.toFinset=C.aux ∧ (IMG).guards.aux.Nodup := by
  let b:=z.2.key
  have P:=(snapshot_columns rows o z w t base tag k cap p scr hits).1
  have A:=snapshot_aux_list rows o z w t base tag k cap p scr hits
  have AF:(IMG).guards.aux=(b.points (List.finRange n)).filter (fun x=>x.isRight):=
    A.trans (congrArg (fun v:List (b.Points (X:=Fin n))=>v.filter (fun x=>x.isRight)) P)
  refine ⟨P.symm,rfl,physicalRange_val _,Fintype.card_fin _,rfl,?_,?_⟩
  · rw [AF]
    exact congrArg (fun t:b.Points (X:=Fin n)→Bool=>((b.points (List.finRange n)).filter t).toFinset)
      (show (fun x:b.Points (X:=Fin n)=>x.isRight)=Shape.PreparedRow.extra from funext (fun x=>by cases x <;>rfl))
  · rw [AF];exact (points_unique b _ (List.nodup_finRange n)).filter _
include hg hc hn F in
theorem snapshot_plan_reads [Nonempty z.2.key.Cells] (xs:FinBook (z.2.key.Points (X:=Fin n)))
    (es:FinBook z.2.key.Cells) (e:es.Id) (x y:xs.Id):
    let C:=w.toCode p scr o List.mem_finRange
    (planPort xs es k (IMG).sockets e x).1=C.print.port (es.equiv e) (xs.equiv x) ∧
    (planDist xs k (IMG).source x y).1=C.print.d (xs.equiv x) (xs.equiv y) := by
  let b:=z.2.key;let i:=es.equiv e;let j:=p.install.edge i
  have R:=(p.fieldReads (X:=Fin n) k i ((p.split.diagram.turn p.flip).src j) j (xs.equiv x)).1
  have S:=snapshot_source_eq rows o z w t base tag k cap p scr hits G hg hc hn F
  refine ⟨(planPort_val xs es k _ e x).trans R,?_⟩
  change (planDist xs k (IMG).source x y).1=ForestRead.read _ (xs.equiv x) (xs.equiv y)
  simp only [planDist,distCell_val,(xs.fetch_spec ..).1,S]
#print axioms snapshot_source_eq
#print axioms snapshot_core_lists
#print axioms snapshot_plan_reads
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
