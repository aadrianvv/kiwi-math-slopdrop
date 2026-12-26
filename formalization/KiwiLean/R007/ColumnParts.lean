import KiwiLean.R007.Durfee
/-! Columns of a finite shape as the actual positive height multiset; exchanging
rows and columns realizes its inverse via mathlib's ordinary partition type. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
def columnParts (μ:YoungDiagram):Multiset ℕ := μ.transpose.rowLens
@[simp] theorem columnParts_sum (μ:YoungDiagram): (columnParts μ).sum=μ.card := by
  simp [columnParts,YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose]
theorem columnParts_pos (μ:YoungDiagram) {j:ℕ} (hj:j∈columnParts μ):0<j :=
  μ.transpose.pos_of_mem_rowLens j hj
theorem columnParts_mem (μ:YoungDiagram) (k:ℕ):
    k∈columnParts μ ↔ ∃j<μ.rowLen 0,μ.colLen j=k := by
  simp [columnParts,YoungDiagram.rowLens]
theorem columnParts_le_iff (μ:YoungDiagram)(d:ℕ):
    (∀k∈columnParts μ,k≤d) ↔ ∀i j,(i,j)∈μ → i<d := by
  constructor
  · intro h i j hj
    have h0:(0,j)∈μ:=μ.up_left_mem (Nat.zero_le _) le_rfl hj
    have hk:μ.colLen j∈columnParts μ:=(columnParts_mem μ _).2 ⟨j,mem_iff_lt_rowLen.mp h0,rfl⟩
    exact (mem_iff_lt_colLen.mp hj).trans_le (h _ hk)
  · intro h k hk
    obtain ⟨j,_,rfl⟩:=(columnParts_mem μ k).1 hk
    by_contra! e
    exact (Nat.lt_irrefl d) (h d j (mem_iff_lt_colLen.mpr e))
def shapeOfHeights (p:Multiset ℕ) (pos:∀{i:ℕ},i∈p→0 < i):YoungDiagram :=
  (ofPartition (⟨p,pos,rfl⟩:Nat.Partition p.sum)).transpose
@[simp] theorem heights_shape (p:Multiset ℕ) (pos:∀{i:ℕ},i∈p→0 < i):
    columnParts (shapeOfHeights p pos)=p := by
  simp [columnParts,shapeOfHeights]
@[simp] theorem shape_heights (μ:YoungDiagram):shapeOfHeights (columnParts μ) (columnParts_pos μ)=μ := by
  have hc:μ.transpose.card=(columnParts μ).sum:=by simp
  have e:(⟨columnParts μ,columnParts_pos μ,rfl⟩:Nat.Partition (columnParts μ).sum)=
      μ.transpose.toPartition hc := by rfl
  unfold shapeOfHeights
  rw [e,YoungDiagram.ofPartition_toPartition,YoungDiagram.transpose_transpose]
theorem columnParts_injective : Function.Injective columnParts := by
  intro μ ν e
  have q:shapeOfHeights (columnParts μ) (columnParts_pos μ)=shapeOfHeights (columnParts ν) (columnParts_pos ν):=by
    congr 1
  simpa only [shape_heights] using q
#print axioms columnParts_le_iff
#print axioms shape_heights
#print axioms columnParts_injective
end KiwiLean.R007
