import KiwiLean.R412.SearchMetadataColumnScan
/-! Stored-column address with an erased bounds proof in the generic
column carrier (avoids reducing arbitrary candidate truth during checking). -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Adaptive.RawMatrix
variable (X I:Type) {E:Type} (n:E→ℕ) (N:ℕ) [Printed X] [Printed I] [Printed E]
variable [Fintype X] [Fintype I] [Fintype E] [DecidableEq X] [DecidableEq I] [DecidableEq E]
def finiteColumn {m:ℕ} (H:Fintype.card (Columns X I n N)=m) (k:Columns X I n N) (t:ℕ) : Fin m×ℕ :=
  let v:=scanColumn X I n N k t (physicalAlphabet X I n N)
  (⟨v.1,((scanColumn_number X I n N H k t).trans_lt ((number X I n N H) k).isLt)⟩,v.2+3)
theorem finiteColumn_spec {m:ℕ} (H:Fintype.card (Columns X I n N)=m) (k:Columns X I n N) (t:ℕ) :
    (finiteColumn X I n N H k t).1=(number X I n N H) k ∧
    (finiteColumn X I n N H k t).2≤1+m*(t+4)+3 := by
  constructor
  · exact Fin.ext (scanColumn_number X I n N H k t)
  · have V:=scanColumn_bound X I n N k t (physicalAlphabet X I n N)
    rw [physicalAlphabet_length,H] at V
    exact Nat.add_le_add_right V 3
#print axioms finiteColumn_spec
end KiwiLean.R412.Adaptive.RawMatrix
