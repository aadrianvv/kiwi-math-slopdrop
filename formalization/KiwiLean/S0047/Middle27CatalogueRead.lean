import KiwiLean.S0047.Middle27TrueArithmetic
import KiwiLean.S0047.FiniteClassListEnergy

/-! The sparse list is identified with the original 27-letter conjugacy coordinates before attaching the genuine Specht character. -/
namespace KiwiLean.S0047.Middle27Genuine
open Finset
noncomputable section

theorem nativeRows (t n k : ℕ) : KiwiLean.S0047.rowsFuel t n k = Middle27Single.rowsFuel t n k := by
  induction t generalizing n k with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => simp only [KiwiLean.S0047.rowsFuel,Middle27Single.rowsFuel,ih]

theorem actual_rows : quickPartitionRows 27 27 = Middle27Single.rowsFuel 54 27 27 := nativeRows _ _ _

def sourceRows : List ℕ := [8,6,4,3,2,2,1,1]
def targetRows : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,1]

def y (u : Multiset ℕ) : ℤ := Middle27True.eps u * FiniteAtlas26.NativeChars.directEndpoint [14,13] (quickFullRows 27 u)
def toy (u : Multiset ℕ) : ℤ := Middle27Single.edgeRow (quickFullRows 27 u)

theorem row_of {v : List ℕ} (hv : v ∈ quickPartitionRows 27 27) : quickFullRows 27 (rowCutType v) = v := by
  rw [quickPartitionRows_eq] at hv
  exact quickFullRows_cut _ _ ((mem_partitionRows _ _ _).mp hv)

theorem valued (v : List ℕ) (hv : v ∈ quickPartitionRows 27 27) :
    y (rowCutType v) = Middle27True.value v := by
  exact congrArg (fun z => Middle27True.eps (rowCutType v) * FiniteAtlas26.NativeChars.directEndpoint [14,13] z) (row_of hv)

theorem toy_at {v : List ℕ} (hv : v ∈ quickPartitionRows 27 27) :
    toy (rowCutType v) = Middle27Single.edgeRow v := by simp only [toy,row_of hv]

#print axioms actual_rows
#print axioms valued
end
end KiwiLean.S0047.Middle27Genuine
