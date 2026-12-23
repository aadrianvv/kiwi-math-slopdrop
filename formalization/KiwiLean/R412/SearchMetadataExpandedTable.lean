import KiwiLean.R412.SearchMetadataChartPairs
import KiwiLean.R412.SearchMetadataWireCount
/-! Paid materialization of every repeated (one form, one width)
chart row as a Fin-indexed physical association table. No use of
Finset.univ.toList for an input-dependent product. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Perturbation.Exact
variable {A B Z E:Type} {a q v e l cap:ℕ}
private theorem cast_finRange {x y:ℕ} (H:x=y):
    cast (congrArg (fun b=>List (Fin b)) H) (List.finRange x)=List.finRange y:=by subst y;rfl
def paidIndices (b:FinBook A) (k:ℕ):List b.Id×ℕ:=
  let n:=wireLength b.data;let v:=physicalRange n.1
  (cast (congrArg (fun j=>List (Fin j)) (wireLength_eq b.data).1) v.1,n.2+v.2*(k+1)+4)
def indexFee (t k:ℕ):=(3*t+1)+8*(t+1)^2*(k+1)+4
theorem paidIndices_spec (b:FinBook A) (k:ℕ):
    (paidIndices b k).1=List.finRange b.data.length ∧ (paidIndices b k).2≤ indexFee b.data.length k:=by
  let n:=wireLength b.data;have N:=wireLength_eq b.data
  refine ⟨?_,?_⟩
  · change cast (congrArg (fun j=>List (Fin j)) N.1) (physicalRange n.1).1=List.finRange b.data.length
    rw [physicalRange_val]; exact cast_finRange N.1
  · change n.2+(physicalRange n.1).2*(k+1)+4≤_
    rw [show n.2=3*b.data.length+1 from N.2,show n.1=b.data.length from N.1]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (physicalRange_cost _)) _) 4
def fillIndices (b:FinBook A) (k:ℕ) (f:b.Id→B×ℕ):=
  let r:=paidIndices b k;let z:=wholeList f r.1;(z.1,r.2+z.2+5)
theorem fillIndices_reads (b:FinBook A) (k:ℕ) (f:b.Id→B×ℕ) (fallback:B) (i:b.Id):
    (pegRead fallback i (fillIndices b k f).1).1=(f i).1:=by
  change (pegRead fallback i (wholeList f (paidIndices b k).1).1).1=_
  rw [wholeList_val,(paidIndices_spec ..).1]
  exact pegRead_on fallback (fun j=>(f j).1) (List.finRange _) i (List.mem_finRange _)
theorem fillIndices_length (b:FinBook A) (k:ℕ) (f:b.Id→B×ℕ):
    (fillIndices b k f).1.length=b.data.length:=by
  simp only [fillIndices,wholeList_val,List.length_map,(paidIndices_spec ..).1,List.length_finRange]
theorem fillIndices_work (b:FinBook A) (k:ℕ) (f:b.Id→B×ℕ) (c:ℕ) (H:∀i,(f i).2≤c):
    (fillIndices b k f).2≤ indexFee b.data.length k+(1+b.data.length*(c+4))+5:=by
  have B:=wholeList_work f (paidIndices b k).1 c (fun i _=>H i)
  have L:(paidIndices b k).1.length=b.data.length:=by rw [(paidIndices_spec ..).1,List.length_finRange]
  rw [L] at B
  exact Nat.add_le_add_right (Nat.add_le_add (paidIndices_spec b k).2 B) 5
def repeatCell (b:FinBook (Fin a×Fin q)) (desk:List (Fin a×Option (B×FormBox E))) (k:ℕ) (i:b.Id):=
  let r:=b.fetch k i;let t:=storedForm desk k r.1.1;(t.1,r.2+t.2+k+3)
def repeatTable (b:FinBook (Fin a×Fin q)) (desk:List (Fin a×Option (B×FormBox E))) (k:ℕ):=
  fillIndices b k (repeatCell b desk k)
theorem repeatTable_read (b:FinBook (Fin a×Fin q)) (desk:List (Fin a×Option (B×FormBox E))) (k:ℕ) (i:b.Id):
    (storedForm (repeatTable b desk k).1 k i).1=(storedForm desk k (b.equiv i).1).1:=by
  change (pegRead none i (fillIndices b k _).1).1=_
  rw [fillIndices_reads];simp only [repeatCell,(b.fetch_spec ..).1]
theorem repeatTable_length (b:FinBook (Fin a×Fin q)) (desk:List (Fin a×Option (B×FormBox E))) (k:ℕ):
    (repeatTable b desk k).1.length=b.data.length:=fillIndices_length b k _
def repeatBill (t d k:ℕ):=let c:=((3*t+2)*(k+1)+k+3)+((3*d+1)*(k+1)+4)+k+3
  indexFee t k+(1+t*(c+4))+5
theorem repeatTable_fee (b:FinBook (Fin a×Fin q)) (desk:List (Fin a×Option (B×FormBox E))) (k:ℕ):
    (repeatTable b desk k).2≤repeatBill b.data.length desk.length k:=by
  apply fillIndices_work
  intro i
  have P:(storedForm desk k (b.fetch k i).1.1).2≤(3*desk.length+1)*(k+1)+4:=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work none _ desk)) 4
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (b.fetch_spec k i).2 P) _) 3
#print axioms repeatTable_read
#print axioms repeatTable_length
#print axioms repeatTable_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
