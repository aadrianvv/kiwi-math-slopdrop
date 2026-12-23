import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchMetadataClockSeeds
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchMetadataDrawing
/-! Product test names are enumerated by actual range and cross-list
machines. The products need not follow a classical Finset.toList order.
One variable index for each form AND each scale is retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Perturbation.Exact
variable {A B E:Type} {v e l cap a q:ℕ}
def pairBook (a q k:ℕ):FinBook (Fin a×Fin q)×ℕ:=by
  let u:=physicalRange a;let v:=physicalRange q;let p:=crossRecords u.1 v.1
  have P:p.1=(List.finRange a ×ˢ List.finRange q):=by
    simp only [p,u,v,crossRecords_val,physicalRange_val]
  have F:∀x:Fin a×Fin q,x∈p.1 :=by rintro ⟨i,j⟩;rw [P,List.mem_product];exact ⟨List.mem_finRange _,List.mem_finRange _⟩
  have N:p.1.Nodup:=by rw [P];exact (List.nodup_finRange a).product (List.nodup_finRange q)
  exact (⟨p.1,N,F⟩,u.2*(k+1)+v.2*(k+1)+p.2*(k+1)+5)
def pairBookFee (a q k:ℕ):=(8*(a+1)^2)*(k+1)+(8*(q+1)^2)*(k+1)+ForestMeter.crossCost a q*(k+1)+5
theorem pairBook_spec (a q k:ℕ):
    (pairBook a q k).1.data=(List.finRange a ×ˢ List.finRange q) ∧
    (pairBook a q k).1.data.length=a*q ∧ (pairBook a q k).2≤pairBookFee a q k := by
  let x:=physicalRange a;let y:=physicalRange q
  have V (t:ℕ):(physicalRange t).1.length=t:=by rw [physicalRange_val,List.length_finRange]
  have C:=crossRecords_cost x.1 y.1
  change _≤ForestMeter.crossCost (physicalRange a).1.length (physicalRange q).1.length at C
  rw [V,V] at C
  have P:(pairBook a q k).1.data=(List.finRange a ×ˢ List.finRange q):=by
    simp only [pairBook,crossRecords_val,physicalRange_val]
  exact ⟨P,by rw [P,List.length_product,List.length_finRange,List.length_finRange],
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (physicalRange_cost a))
      (Nat.mul_le_mul_right _ (physicalRange_cost q))) (Nat.mul_le_mul_right _ C)) 5⟩
/-- Each increment or fetched name pays for a whole name-sized move. -/
def pairWidth (b:FinBook (Fin a×Fin q)) (k:ℕ) (i:b.Id):Fraction×ℕ:=
  let u:=b.fetch k i;let q:=dyadicWire u.1.2.val;(q.1,u.2+q.2+k+3)
theorem pairWidth_spec (b:FinBook (Fin a×Fin q)) (k:ℕ) (i:b.Id):
    (pairWidth b k i).1.read=(2:ℚ)^(b.equiv i).2.val ∧ (pairWidth b k i).1.valid ∧
    (pairWidth b k i).1.width≤q+2 ∧ (pairWidth b k i).2≤((3*b.data.length+2)*(k+1)+k+3)+(3*q+7)+k+3:=by
  let u:=b.fetch k i;have B:=dyadicWire_spec u.1.2.val
  have Q:u.1.2.val≤q:=u.1.2.isLt.le
  refine ⟨?_,B.2.1,B.2.2.1.trans (by omega),?_⟩
  · change (dyadicWire u.1.2.val).1.read=_;rw [B.1,show u.1=b.equiv i from (b.fetch_spec ..).1]
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (b.fetch_spec k i).2
      (B.2.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 Q) 7))) _) 3
def repeatScript (s:PanelForms.Script B E v e l cap) (q:ℕ) (b:FinBook (Fin s.1.val×Fin q)):
    PanelForms.Script B E v e l b.data.length :=
  ⟨⟨b.data.length,Nat.lt_succ_self _⟩,fun i=>s.2 (b.equiv i).1⟩
theorem repeat_selector {X:Type} [DecidableEq B] (s:PanelForms.Script B E v e l cap) (q:ℕ)
    (b:FinBook (Fin s.1.val×Fin q)) (tag:X→B) (i:b.Id):
    PanelForms.selector (repeatScript s q b) tag i=PanelForms.selector s tag (b.equiv i).1:=rfl
#print axioms pairBook_spec
#print axioms pairWidth_spec
#print axioms repeat_selector
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
