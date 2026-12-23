import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchMetadataOrdinalForms
import KiwiLean.R412.SearchMetadataBoundedAny
/-! Runtime finite-domain menu and source readers. The order sheet takes
the actual printed form row (preserving duplicates), not a fresh shape
enumeration. All source/ghost identifications go through stored names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter Perturbation.Exact
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {b:Shape h}
  {p:Placement H b} {scr:b.Script} {I C:Type} (s:Snapshot b I C p scr n)
  (D:OrdinalPage (b.Points (X:=Fin n)) I b.Cells)
def ordinalTag (i:D.xs.Id):b.Palette×ℕ:=
  let a:=D.xs.fetch s.width i;let q:=readTagAt b s.tags s.tagBase a.1
  (q.1,a.2+q.2*(s.width+1)+4)
def ordinalForms:=writePanel D.es s.width s.panel
def ordinalForbidden (e:D.es.Id) (x:D.xs.Id):Bool×ℕ:=
  let v:=D.xs.fetch s.width x;let r:=D.es.fetch s.width e;let f:=flagRead s.guards.frozen s.width (r.1,v.1)
  (f.1,v.2+r.2+f.2+4)
def ordinalAux (x:D.xs.Id):Bool×ℕ:=
  let v:=D.xs.fetch s.width x;let f:=ForestMeter.anyQ (fun u=>(decide (v.1=u),s.width+3)) s.guards.aux
  (f.1,v.2+f.2+3)
def inputSlot (x:Fin n):D.xs.Id×ℕ:=D.xs.locate s.width (.inl x)
def unSlot (x:D.xs.Id):Option (Fin n)×ℕ:=
  let v:=D.xs.fetch s.width x;(v.1.elim some (fun _=>none),v.2+s.width+3)
theorem ordinalTag_exact (x:D.xs.Id): (s.ordinalTag D x).1=(readTagAt b s.tags s.tagBase (D.xs.equiv x)).1 := by
  simp only [ordinalTag,(D.xs.fetch_spec ..).1]
theorem ordinalForbidden_exact (e:D.es.Id) (x:D.xs.Id):
    (s.ordinalForbidden D e x).1=(flagRead s.guards.frozen s.width (D.es.equiv e,D.xs.equiv x)).1 := by
  simp only [ordinalForbidden,(D.es.fetch_spec ..).1,(D.xs.fetch_spec ..).1]
theorem ordinalAux_exact (x:D.xs.Id):
    (s.ordinalAux D x).1=true↔D.xs.equiv x∈s.guards.aux:=by
  simp only [ordinalAux,ForestMeter.anyQ_iff,(D.xs.fetch_spec ..).1,decide_eq_true_eq]
  exact ⟨fun ⟨_,hu,rfl⟩=>hu,fun H=>⟨_,H,rfl⟩⟩
theorem inputSlot_exact (x:Fin n):
    (s.inputSlot D x).1=D.xs.equiv.symm (.inl x) ∧ (s.unSlot D (s.inputSlot D x).1).1=some x:=by
  have E:=(D.xs.locate_spec s.width (.inl x)).1
  refine ⟨E,?_⟩
  simp only [unSlot,inputSlot,(D.xs.fetch_spec ..).1,E,Equiv.apply_symm_apply,Sum.elim_inl]
def fetchFee (c k:ℕ):=(3*c+2)*(k+1)+k+3
theorem chartWire_fees (e:D.es.Id) (x:D.xs.Id):
    (s.ordinalTag D x).2≤fetchFee D.xs.data.length s.width+(3*s.tags.length+1+2)*(s.width+1)+4 ∧
    (s.ordinalForbidden D e x).2≤fetchFee D.xs.data.length s.width+fetchFee D.es.data.length s.width+
      ((3*s.guards.frozen.length+1)*(s.width+1)+3)+4 ∧
    (s.ordinalAux D x).2≤fetchFee D.xs.data.length s.width+(s.guards.aux.length*(s.width+3+3)+2)+3 := by
  let v:=D.xs.fetch s.width x;let r:=D.es.fetch s.width e
  have U:=D.xs.fetch_spec s.width x;have R:=D.es.fetch_spec s.width e
  have P:(readTagAt b s.tags s.tagBase v.1).2≤3*s.tags.length+1+2:=
    Nat.add_le_add_right (pegRead_work (s.tagBase,0) v.1 s.tags) 2
  exact ⟨Nat.add_le_add_right (Nat.add_le_add U.2 (Nat.mul_le_mul_right _ P)) 4,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add U.2 R.2) (flagRead_fee s.guards.frozen s.width (r.1,v.1))) 4,
    Nat.add_le_add_right (Nat.add_le_add U.2 (ForestMeter.anyQ_work (fun u=>(decide (v.1=u),s.width+3)) (s.width+3) (fun _=>le_rfl) s.guards.aux)) 3⟩
#print axioms ordinalTag_exact
#print axioms ordinalForbidden_exact
#print axioms ordinalAux_exact
#print axioms inputSlot_exact
#print axioms chartWire_fees
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.Snapshot
