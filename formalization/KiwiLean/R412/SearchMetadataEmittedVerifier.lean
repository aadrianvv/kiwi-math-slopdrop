import KiwiLean.R412.SearchMetadataRegisterFinish
import KiwiLean.R412.SearchMetadataPageFields
import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchMetadataVerifierShelf
/-! Final visible source/index adapter. Select the topology by the
physical shape key (never by a winning graph), separately from the paid
page's rule tape. A selected verifier tile exists on every emitted record.
The two selections match even on an accepted wrong row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
open scoped Classical
noncomputable section
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {scr:z.2.key.Script}
namespace PageMeta
variable (v:PageMeta H z scr) (d:OrdinalPage (z.2.key.Points (X:=Fin n)) v.I z.2.key.Cells)
def verifier:=verifierAt H z.2.key v.img.width
structure Ready where
  tile:VerifierTile H z.2.key
  arrays:FinishArrays d.xs.data.length d.es.data.length tile.desk.gaps.data.length tile.desk.verts.data.length
    tile.desk.fresh.data.length n
def prepareGeometry : Option (v.Ready d)×ℕ :=
  let q:=v.verifier
  match q.1 with
  | none=>(none,q.2+3)
  | some t=>let a:=measuredFinish t.desk d.xs d.es v.img.width v.img.rulers v.img.sockets v.origin
            (some ⟨t,a.1⟩,q.2+a.2+6)
theorem prepareGeometry_complete (p:Placement H z.2.key) (hp:placementBook H z.2.key=some p):
    let t:=freezeVerifier H p
    let a:=measuredFinish t.desk d.xs d.es v.img.width v.img.rulers v.img.sockets v.origin
    (v.prepareGeometry d).1=some (⟨t,a.1⟩:v.Ready d) ∧ (v.prepareGeometry d).2=v.verifier.2+a.2+6 := by
  have P:v.verifier.1=some (freezeVerifier H p):=verifierAt_present H _ _ _ hp
  simp only [prepareGeometry,P,and_self]
theorem prepareGeometry_setupFee (p:Placement H z.2.key) (hp:placementBook H z.2.key=some p):
    let a:=verifierBooks p;let k:=v.img.width
    (v.prepareGeometry d).2≤(1+Fintype.card (Shape h)*(k+5)+4)+
      (fillBill d.es.data.length a.gaps.data.length a.verts.data.length n k
        (planCellBill d.es.data.length v.img.rulers.length d.xs.data.length v.img.sockets.closed.length a.cells.data.length k)
        (cutCellBill a.gaps.data.length a.verts.data.length d.xs.data.length k)
        (nodeBill a.verts.data.length d.xs.data.length k) (addressCap d.xs.data.length k+3)+
        (3*d.es.data.length+1)+(3*a.gaps.data.length+1)+(3*a.verts.data.length+1)+9)+6 := by
  dsimp only
  rw [(v.prepareGeometry_complete d p hp).2,measuredFinish_cost]
  exact Nat.add_le_add_right (Nat.add_le_add (verifierAt_exact H _ _).2
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (setupFinish_fee ..) _) _) _) 9)) 6
end PageMeta
namespace PriceCase
variable (a:PriceCase h k) (s:a.z.2.key.Script) (ok:(∃p,placementBook H a.z.2.key=some p)∧Nonempty a.z.2.key.Cells)
  (width:ℕ) (eq:width=a.d) (p:Placement H a.z.2.key) (hp:placementBook H a.z.2.key=some p)
set_option quotPrecheck false
local notation "V" => (a.put H s ok width eq).1
include hp in
theorem emittedVerifier_equal :
    (V).verifier.1=some (freezeVerifier H p) ∧ (V).tile.place=p := by
  exact ⟨verifierAt_present H _ _ p hp,congrArg HostTile.place (a.put_reads H s ok width eq p hp).2.2.1⟩
#print axioms emittedVerifier_equal
end PriceCase
#print axioms PageMeta.prepareGeometry_complete
#print axioms PageMeta.prepareGeometry_setupFee
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
