import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.SearchTapeSupplyRows
/-! Paid full address dictionary for the grid tape. Its size is the number
of slots, never the number of grid values: each address occurs exactly
once in the parser's original edge × level × copy × vertex order. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Perturbation Perturbation.Exact
variable {X E A B:Type} {l M:ℕ}
def rangeBook (n k:ℕ):FinBook (Fin n)×ℕ :=
  let v:=physicalRange n;let T:=physicalRange_val n
  (⟨v.1,by rw [show v.1=List.finRange n from T];exact List.nodup_finRange n,
    fun x=>by rw [show v.1=List.finRange n from T];exact List.mem_finRange x⟩,v.2*(k+1)+3)
def rangeBookFee (n k:ℕ):=8*(n+1)^2*(k+1)+3
theorem rangeBook_spec (n k:ℕ):
    (rangeBook n k).1.data=List.finRange n ∧ (rangeBook n k).2≤rangeBookFee n k :=
  ⟨physicalRange_val _,Nat.add_le_add_right (Nat.mul_le_mul_right _ (physicalRange_cost n)) 3⟩
def productBook (a:FinBook A) (b:FinBook B) (k:ℕ):FinBook (A×B)×ℕ := by
  let v:=crossRecords a.data b.data
  have E:v.1=a.data ×ˢ b.data:=crossRecords_val .. 
  exact (⟨v.1,by rw [E];exact a.unique.product b.unique,fun i=>by rw [E];exact List.mem_product.mpr ⟨a.total i.1,b.total i.2⟩⟩,v.2*(k+1)+4)
def prodReadFee (a b k:ℕ):=crossCost a b*(k+1)+4
theorem productBook_spec (a:FinBook A) (b:FinBook B) (k:ℕ):
    (productBook a b k).1.data=a.data ×ˢ b.data ∧ (productBook a b k).2≤prodReadFee a.data.length b.data.length k :=
  ⟨crossRecords_val ..,Nat.add_le_add_right (Nat.mul_le_mul_right _ (crossRecords_cost ..)) 4⟩
def slotBook (xs:FinBook X) (es:FinBook E) (l M k:ℕ):FinBook (Slots X E l M)×ℕ :=
  let a:=rangeBook (l+4) k;let b:=rangeBook M k
  let x:=productBook b.1 xs k;let y:=productBook a.1 x.1 k;let z:=productBook es y.1 k
  (z.1,a.2+b.2+x.2+y.2+z.2+7)
def slotBookFee (x e l M k:ℕ):=rangeBookFee (l+4) k+rangeBookFee M k+prodReadFee M x k+
  prodReadFee (l+4) (M*x) k+prodReadFee e ((l+4)*(M*x)) k+7
theorem slotBook_spec (xs:FinBook X) (es:FinBook E) (l M k:ℕ):
    (slotBook xs es l M k).1.data=slotNames xs.data es.data l M ∧
    (slotBook xs es l M k).1.data.length=slotAddressCount xs.data.length es.data.length l M ∧
    (slotBook xs es l M k).2≤slotBookFee xs.data.length es.data.length l M k := by
  let a:=rangeBook (l+4) k;let b:=rangeBook M k
  let x:=productBook b.1 xs k;let y:=productBook a.1 x.1 k;let z:=productBook es y.1 k
  have S:(slotBook xs es l M k).1.data=slotNames xs.data es.data l M:=by
    simp only [slotBook,(productBook_spec ..).1,(rangeBook_spec ..).1,slotNames]
  have la:a.1.data.length=l+4:=by rw [show a.1.data=List.finRange (l+4) from (rangeBook_spec ..).1,List.length_finRange]
  have lb:b.1.data.length=M:=by rw [show b.1.data=List.finRange M from (rangeBook_spec ..).1,List.length_finRange]
  have lx:x.1.data.length=M*xs.data.length:=by rw [show x.1.data=b.1.data ×ˢ xs.data from (productBook_spec ..).1,List.length_product,lb]
  have ly:y.1.data.length=(l+4)*(M*xs.data.length):=by
    rw [show y.1.data=a.1.data ×ˢ x.1.data from (productBook_spec ..).1,List.length_product,la,lx]
  have F:=(productBook_spec b.1 xs k).2;rw [lb] at F
  have G:=(productBook_spec a.1 x.1 k).2;rw [la,lx] at G
  have H:=(productBook_spec es y.1 k).2;rw [ly] at H
  exact ⟨S,by rw [S];simp only [slotNames,slotAddressCount,List.length_product,List.length_finRange],
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (rangeBook_spec (l+4) k).2 (rangeBook_spec M k).2) F) G) H) 7⟩
#print axioms rangeBook_spec
#print axioms productBook_spec
#print axioms slotBook_spec
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
