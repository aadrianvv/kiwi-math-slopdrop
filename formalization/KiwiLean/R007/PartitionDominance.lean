import KiwiLean.R007.CellSums
/-! Global majorization of two equal-size partitions can be checked using
only the row and conjugate prefix inequalities through the Durfee cut.
This is the actual finite reduction feeding the comparison persistence event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
def Dominates (A B:YoungDiagram):Prop := ∀k,rowPrefix B k ≤ rowPrefix A k
theorem dominates_dual {A B:YoungDiagram}(hsize:A.card=B.card)(h:Dominates A B):
    Dominates B.transpose A.transpose := by
  intro j
  let k:=B.colLen j
  have E:=prefix_dual_contact B.transpose j
  simp only [prefix_transpose,colPrefix_transpose,rowLen_transpose,card_transpose] at E
  have H:=prefix_dual_bound A k j
  have K:=h k
  change colPrefix B j+rowPrefix B k=B.card+j*k at E
  rw [Nat.mul_comm j k] at E
  rw [hsize] at H
  change rowPrefix B k≤rowPrefix A k at K
  simp only [prefix_transpose]
  omega
theorem dominates_dual_iff {A B:YoungDiagram}(hsize:A.card=B.card):
    Dominates A B ↔ Dominates B.transpose A.transpose := by
  constructor
  · exact dominates_dual hsize
  · intro h
    simpa only [transpose_transpose] using dominates_dual (by simpa only [card_transpose] using hsize.symm : B.transpose.card=A.transpose.card) h
theorem nextRow_small (A:YoungDiagram)(k:ℕ)(h:side A≤k) : A.rowLen k≤side A := by
  by_contra! H
  have E:=below_or_right A (mem_iff_lt_rowLen.mpr H)
  omega
theorem dominates_at_durfee {A B:YoungDiagram}(hsize:A.card=B.card)(D:ℕ)(hD:side A≤D):
    Dominates A B ↔
      (∀k≤D,rowPrefix B k≤rowPrefix A k) ∧ (∀j≤D,colPrefix A j≤colPrefix B j) := by
  constructor
  · intro h
    exact ⟨fun k _=>h k,fun j _=>by simpa only [prefix_transpose] using dominates_dual hsize h j⟩
  · rintro ⟨rows,cols⟩ k
    by_cases H:k≤D
    · exact rows k H
    · let j:=A.rowLen k
      have jD:j≤D:=(nextRow_small A k (by omega)).trans hD
      have C:=cols j jD
      have U:=prefix_dual_bound B k j
      have V:=prefix_dual_contact A k
      change rowPrefix A k+colPrefix A j=A.card+k*j at V
      rw [hsize] at V
      omega
theorem partition_dominance_rows_cols {n:ℕ}(p s:Nat.Partition n):
    Dominates (ofPartition p) (ofPartition s) ↔
      let d:=max (side (ofPartition p)) (side (ofPartition s))
      (∀k≤d,rowPrefix (ofPartition s) k≤rowPrefix (ofPartition p) k) ∧
      (∀j≤d,colPrefix (ofPartition p) j≤colPrefix (ofPartition s) j) :=
  dominates_at_durfee ((card_ofPartition p).trans (card_ofPartition s).symm) _ (le_max_left _ _)
#print axioms dominates_dual_iff
#print axioms dominates_at_durfee
#print axioms partition_dominance_rows_cols
end KiwiLean.R007