import KiwiLean.R007.PartitionShapes
import KiwiLean.R007.ArrayCuts
import KiwiLean.R007.PartitionDominance
/-! Exact finite comparison event, continuing rows and reversed columns
through the greater side when the two sides are unequal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
def DurfeeCode.shape (u:DurfeeCode):YoungDiagram := ((sideArrays u.d).symm u.counts).val
@[simp] theorem code_side (u:DurfeeCode) : side u.shape=u.d := ((sideArrays u.d).symm u.counts).property
@[simp] theorem code_card (u:DurfeeCode) : u.shape.card=u.area := size_arrays_inv _ _
def DurfeeCode.rowTest (u:DurfeeCode)(k:ℕ):ℕ := if k≤u.d then k*u.d+cappedMass k u.counts.1 else rowPrefix u.shape k
def DurfeeCode.colTest (u:DurfeeCode)(k:ℕ):ℕ := if k≤u.d then k*u.d+cappedMass k u.counts.2 else colPrefix u.shape k
@[simp] theorem rowTest_reads (u:DurfeeCode)(k:ℕ):u.rowTest k=rowPrefix u.shape k := by
  unfold DurfeeCode.rowTest
  split_ifs with h
  · exact (array_prefix_rows _ _ _ h).symm
  · rfl
@[simp] theorem colTest_reads (u:DurfeeCode)(k:ℕ):u.colTest k=colPrefix u.shape k := by
  unfold DurfeeCode.colTest
  split_ifs with h
  · exact (array_prefix_columns _ _ _ h).symm
  · rfl
theorem pair_array_comparison (u v:DurfeeCode)(h:u.area=v.area):
    Dominates u.shape v.shape ↔
      (∀k≤max u.d v.d,v.rowTest k≤u.rowTest k) ∧ (∀k≤max u.d v.d,u.colTest k≤v.colTest k) := by
  simpa only [rowTest_reads,colTest_reads] using
    dominates_at_durfee (by simpa only [code_card] using h : u.shape.card=v.shape.card)
      (max u.d v.d) (by rw [code_side]; exact le_max_left _ _)
theorem conjugate_array_comparison (u:DurfeeCode):
    Dominates u.shape.transpose u.shape ↔ ∀k≤u.d,cappedMass k u.counts.1≤cappedMass k u.counts.2 := by
  rw [dominates_at_durfee (card_transpose _) u.d (by rw [side_transpose,code_side])]
  simp only [prefix_transpose,colPrefix_transpose,and_self]
  constructor <;> intro H k hk
  · have K:=H k hk
    change rowPrefix ((sideArrays u.d).symm u.counts).val k≤colPrefix ((sideArrays u.d).symm u.counts).val k at K
    rw [array_prefix_rows _ _ _ hk,array_prefix_columns _ _ _ hk] at K
    omega
  · change rowPrefix ((sideArrays u.d).symm u.counts).val k≤colPrefix ((sideArrays u.d).symm u.counts).val k
    rw [array_prefix_rows _ _ _ hk,array_prefix_columns _ _ _ hk]
    exact Nat.add_le_add_left (H k hk) _
def GraphicCuts (μ:YoungDiagram):Prop := ∀k≤side μ,rowPrefix μ k+k≤colPrefix μ k
theorem graphic_cuts_in_arrays (u:DurfeeCode):GraphicCuts u.shape ↔
    ∀k≤u.d,cappedMass k u.counts.1+k≤cappedMass k u.counts.2 := by
  simp only [GraphicCuts,code_side]
  constructor <;> intro H k hk
  · have E:=H k hk
    change rowPrefix ((sideArrays u.d).symm u.counts).val k+k≤colPrefix ((sideArrays u.d).symm u.counts).val k at E
    rw [array_prefix_rows _ _ _ hk,array_prefix_columns _ _ _ hk] at E
    omega
  · change rowPrefix ((sideArrays u.d).symm u.counts).val k+k≤colPrefix ((sideArrays u.d).symm u.counts).val k
    rw [array_prefix_rows _ _ _ hk,array_prefix_columns _ _ _ hk,Nat.add_assoc]
    exact Nat.add_le_add_left (H k hk) _
#print axioms pair_array_comparison
#print axioms conjugate_array_comparison
#print axioms graphic_cuts_in_arrays
end KiwiLean.R007