import KiwiLean.R412.SearchMetadataColumnNames

/-! Auditable column-name alphabet and address scan for every concrete LP.
Building the printed type-class instance is done once for generic carrier
alphabets, never by reducing a concrete tree or solver. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Adaptive.RawMatrix
variable (X I : Type) {E : Type} (n : E→ℕ) (N : ℕ) [Printed X] [Printed I] [Printed E]
variable [Fintype X] [Fintype I] [Fintype E] [DecidableEq X] [DecidableEq I] [DecidableEq E]

/-- Explicit constructor instances avoid synthesizing equality for a fully
expanded host-dependent column type. The scan is structurally computable. -/
def scanColumn (k : Columns X I n N) (t:ℕ) (as:List (Columns X I n N)) :=
  Routing.Diagram.Search.StaticMeter.scanIdx k t as
omit [Printed X] [Printed I] [Printed E] [Fintype X] [Fintype I] [Fintype E] in
theorem scanColumn_bound (k:Columns X I n N) (t:ℕ) (as:List (Columns X I n N)) :
    (scanColumn X I n N k t as).2≤1+as.length*(t+4) :=
  Routing.Diagram.Search.StaticMeter.scanIdx_cost k t as
theorem scanColumn_number {m:ℕ} (h:Fintype.card (Columns X I n N)=m) (k:Columns X I n N) (t:ℕ) :
    (scanColumn X I n N k t (physicalAlphabet X I n N)).1=((number X I n N h) k).val :=
  physicalAlphabet_number X I n N h k t
end KiwiLean.R412.Adaptive.RawMatrix
