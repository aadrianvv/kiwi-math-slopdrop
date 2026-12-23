import KiwiLean.R412.SearchMetadataSlotBook
import KiwiLean.R412.SearchTerminalCarrierTransport
import KiwiLean.R412.SearchTapeSheetReads
/-! Paid two-way permutation of the exact slot tape. readSlotDraw fetches
the original parsed field, not a resampled word or a chosen enumeration.
The same input grid is pushed forward by the emitted vertex/edge lists. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Adaptive Perturbation Perturbation.Exact Bump.Exact
variable {X E:Type} [DecidableEq X] [DecidableEq E] {l M N R T t m w:ℕ}
  (xs:FinBook X) (es:FinBook E) (sb:FinBook (Slots X E l M))
def slotIndex:sb.Id≃Slots xs.Id es.Id l M:=sb.equiv.trans (Carrier.slot xs.equiv.symm es.equiv.symm)
def slotOut (k:ℕ) (i:sb.Id):Slots xs.Id es.Id l M×ℕ:=
  let a:=sb.fetch k i;let g:=es.locate k a.1.1;let x:=xs.locate k a.1.2.2.2
  ((g.1,a.1.2.1,a.1.2.2.1,x.1),a.2+g.2+x.2+3*k+6)
def slotBack (k:ℕ) (i:Slots xs.Id es.Id l M):sb.Id×ℕ:=
  let g:=es.fetch k i.1;let x:=xs.fetch k i.2.2.2;let r:=sb.locate k (g.1,i.2.1,i.2.2.1,x.1)
  (r.1,g.2+x.2+r.2+3*k+6)
theorem slotOut_val (k:ℕ) (i:sb.Id):
    (slotOut xs es sb k i).1=slotIndex xs es sb i := by
  simp only [slotOut,(sb.fetch_spec ..).1,(es.locate_spec ..).1,(xs.locate_spec ..).1]
  rfl
theorem slotBack_val (k:ℕ) (i:Slots xs.Id es.Id l M):
    (slotBack xs es sb k i).1=(slotIndex xs es sb).symm i := by
  simp only [slotBack,(xs.fetch_spec ..).1,(es.fetch_spec ..).1,(sb.locate_spec ..).1]
  rfl
theorem slotIndex_fees (k:ℕ) (u:sb.Id) (i:Slots xs.Id es.Id l M):
    (slotOut xs es sb k u).2≤((3*sb.data.length+2)*(k+1)+k+3)+(1+es.data.length*(k+4)+3)+
      (1+xs.data.length*(k+4)+3)+3*k+6 ∧
    (slotBack xs es sb k i).2≤((3*es.data.length+2)*(k+1)+k+3)+((3*xs.data.length+2)*(k+1)+k+3)+
      (1+sb.data.length*(k+4)+3)+3*k+6 :=
  ⟨Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (sb.fetch_spec ..).2
    (es.locate_spec ..).2) (xs.locate_spec ..).2) _) 6,
   Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (es.fetch_spec ..).2
    (xs.fetch_spec ..).2) (sb.locate_spec ..).2) _) 6⟩
variable (ex:X→X→Bool×ℕ) (ee:E→E→Bool×ℕ)
def readSlotDraw (k w:ℕ) (s:SupplySheet X E R M N l T t) (u:sb.Id):Word×ℕ:=
  let x:=sb.fetch k u;let a:=s.slotWord ex ee w x.1;(a.1,x.2+a.2+3)
theorem readSlotDraw_fee (k w:ℕ) (s:SupplySheet X E R M N l T t) (i:sb.Id) (cx ce:ℕ)
    (Xcost:∀a b,(ex a b).2≤cx) (Ecost:∀a b,(ee a b).2≤ce):
    (readSlotDraw sb ex ee k w s i).2≤((3*sb.data.length+2)*(k+1)+k+3)+
      ((1+s.slot.length*(slotCompare l M cx ce+3))+(2+3*w)+3)+3 :=
  Nat.add_le_add_right (Nat.add_le_add (sb.fetch_spec ..).2 ((sheetWords_fee s ex ee cx ce w Xcost Ecost).2.2 _)) 3
variable [Fintype X]
theorem readSlotDraw_value (k:ℕ) (u:RawSupply X E M N m l w T t) (tail:Word) (i:sb.Id)
    (Ex:∀a b,(ex a b).1=true↔a=b) (Ee:∀a b,(ee a b).1=true↔a=b):
    let R:=outer m (cutBound N (Fintype.card X))
    let sh:=(receiveSheet xs.data es.data R M N l w T t (serializeSupply xs.data es.data u++tail)).1.1
    let grid:=Carrier.grid xs.equiv.symm es.equiv.symm (fun j=>fieldEquiv w (u.2.2 j))
    value (readSlotDraw sb ex ee k w sh i).1=(grid (slotIndex xs es sb i)).val := by
  dsimp only
  have B:=(sheetWords_read xs.data es.data xs.total es.total ex ee Ex Ee u tail).2.2 (sb.equiv i)
  unfold readSlotDraw;dsimp only;rw [(sb.fetch_spec ..).1,B]
  change value (List.ofFn (u.2.2 (sb.equiv i)))=
    (fieldEquiv w (u.2.2 ((Carrier.slot xs.equiv.symm es.equiv.symm).symm
      (Carrier.slot xs.equiv.symm es.equiv.symm (sb.equiv i))))).val
  rw [Equiv.symm_apply_apply,fieldEquiv_val]
#print axioms slotOut_val
#print axioms slotBack_val
#print axioms slotIndex_fees
#print axioms readSlotDraw_fee
#print axioms readSlotDraw_value
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
