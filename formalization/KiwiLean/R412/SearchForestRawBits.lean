import KiwiLean.R412.SearchForestSourceCells

/-! A genuinely sequential Boolean tape for the row-major source adjacency.
The reader pays for traversal, index calculation and all copied source
cells; it does not presume constant-time graph or random-access memory. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch

def seekCell : List Bool→ℕ→Bool×ℕ
  | [],_ => (false,1)
  | b::_,0 => (b,2)
  | _::bs,k+1 => let q:=seekCell bs k; (q.1,q.2+3)
theorem seekCell_val (bs:List Bool) (k:ℕ) : (seekCell bs k).1=bs[k]?.getD false := by
  induction bs generalizing k with
  | nil => simp [seekCell]
  | cons b bs ih => cases k <;> simp [seekCell,ih]
theorem seekCell_work (bs:List Bool) (k:ℕ) : (seekCell bs k).2≤3*bs.length+2 := by
  induction bs generalizing k with
  | nil => simp [seekCell]
  | cons b bs ih =>
    cases k with
    | zero => simp [seekCell]
    | succ k => have H:=ih k; simp only [seekCell,List.length_cons,Nat.mul_succ]; omega

def flatAdj {n:ℕ} (bits:List Bool) (x y:Fin n) := bits[x.val*n+y.val]?.getD false
def tapeReadCost (n:ℕ) := 3*n^2+2+220*(n+2)^2
def tapeProbe {n:ℕ} (bits:List Bool) (x y:Fin n) :=
  let q:=seekCell bits (x.val*n+y.val)
  (q.1,q.2+220*(n+2)^2)
theorem flat_address_lt {n:ℕ} (x y:Fin n) : x.val*n+y.val<n^2 := by
  calc x.val*n+y.val < x.val*n+n := Nat.add_lt_add_left y.isLt _
       _ = (x.val+1)*n := (Nat.succ_mul ..).symm
       _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ x.isLt
theorem tapeProbe_heat {n:ℕ} (bits:List Bool) (he:bits.length≤n^2) (x y:Fin n) :
    (tapeProbe bits x y).1=flatAdj bits x y ∧ (tapeProbe bits x y).2≤tapeReadCost n := by
  refine ⟨seekCell_val ..,?_⟩
  exact Nat.add_le_add_right ((seekCell_work ..).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 he) 2)) _
def tapeCells (n:ℕ) (bits:List Bool) := matrixCells (tapeProbe bits) (List.finRange n)
theorem tapeCells_eq (n:ℕ) (bits:List Bool) :
    edgeVal (rowEdge (tapeCells n bits).1)=flatAdj bits := by
  funext x y
  have H:(x,y)∈(pairRows (List.finRange n) (List.finRange n)).1 :=
    (pairRows_val ..) ▸ List.mem_product.mpr ⟨List.mem_finRange x,List.mem_finRange y⟩
  exact (readCells_actual (tapeProbe bits) _ x y H).trans (seekCell_val ..)
theorem tapeCells_work (n:ℕ) (bits:List Bool) (he:bits.length≤n^2) :
    (tapeCells n bits).1.length=n^2 ∧ (tapeCells n bits).2≤arcEntryCost n (tapeReadCost n) := by
  unfold tapeCells; refine ⟨by rw [matrixCells_count,List.length_finRange],?_⟩
  simpa only [List.length_finRange] using matrixCells_work (tapeProbe (n:=n) bits) (tapeReadCost n) (fun x y=>(tapeProbe_heat bits he x y).2) (List.finRange n)
#print axioms flat_address_lt
#print axioms tapeCells_eq
#print axioms tapeCells_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

