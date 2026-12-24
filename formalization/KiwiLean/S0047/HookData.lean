import KiwiLean.S0047.RimRows

/-! The exact hook product expressed only in finite row data, with no search over arbitrary
partitions and with at most one factor per cell. -/
namespace KiwiLean.S0047
open Finset YoungDiagram

def columnCount (u : List ℕ) (j : ℕ) : ℕ :=
  (range u.length |>.filter fun i => j < readRow u i).card

@[simp] theorem columnCount_rowLens (μ : YoungDiagram) (j : ℕ) :
    columnCount μ.rowLens j = μ.colLen j := by
  unfold columnCount
  have he : ((range μ.rowLens.length).filter fun i => j < readRow μ.rowLens i) = range (μ.colLen j) := by
    ext i
    simp only [mem_filter,mem_range,length_rowLens,readRow_rowLens,←mem_iff_lt_rowLen,mem_iff_lt_colLen]
    exact and_iff_right_of_imp fun hj => hj.trans_le (μ.colLen_anti 0 j (Nat.zero_le _))
  rw [he, Finset.card_range]

def hookAt (u : List ℕ) (c : ℕ × ℕ) : ℕ :=
  (readRow u c.1 - c.2 - 1) + (columnCount u c.2 - c.1 - 1) + 1

def hookRowDimension (u : List ℕ) : ℤ :=
  (u.sum.factorial / ∏ c ∈ YoungDiagram.cellsOfRowLens u, hookAt u c : ℕ)

#print axioms columnCount_rowLens
end KiwiLean.S0047
