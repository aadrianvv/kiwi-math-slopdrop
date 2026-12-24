import KiwiLean.R412.SearchStaticLPColumns

/-! Auditable column-name alphabet and address scan for every concrete LP.
Building the printed type-class instance is done once for generic carrier
alphabets, never by reducing a concrete tree or solver. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Adaptive.RawMatrix
variable (X I : Type) {E : Type} (n : E→ℕ) (N : ℕ) [Printed X] [Printed I] [Printed E]
def physicalAlphabet : List (Columns X I n N) := Printed.list (Columns X I n N)
variable [Fintype X] [Fintype I] [Fintype E] [DecidableEq X] [DecidableEq I] [DecidableEq E]
omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem physicalAlphabet_length :
    (physicalAlphabet X I n N).length=Fintype.card (Columns X I n N) := Printed.length _
theorem physicalAlphabet_number {m:ℕ} (h:Fintype.card (Columns X I n N)=m) (k:Columns X I n N) (t:ℕ) :
    (Routing.Diagram.Search.StaticMeter.scanIdx k t (physicalAlphabet X I n N)).1=((number X I n N h) k).val :=
  Routing.Diagram.Search.StaticMeter.scanIdx_number h k t
end KiwiLean.R412.Adaptive.RawMatrix
