import KiwiLean.R412.SearchTapePhysicalNamesBase
import KiwiLean.R412.GuessCode

/-! Read back a physical row system at the exact LP names of a program,
without changing its matrix, list order, or bit-size bound. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive Routing
variable {V Y E:Type} {H:Diagram Y E} (C:Code V H)
structure OriginalLPFacts : Prop where
  cover : ∀j:C.ι,j∈C.order
  box : C.problem.box
  size : C.problem.bits C.bits
theorem OriginalLPFacts.from_source (matrix:System C.ι C.m) (o:List C.ι) (s:ℕ)
    (ep:C.problem=matrix) (eo:C.order=o) (ew:C.bits=s)
    (cover:∀j,j∈o) (box:matrix.box) (size:matrix.bits s) : OriginalLPFacts C := by
  constructor
  · rw [eo]; exact cover
  · rw [ep]; exact box
  · rw [ep,ew]; exact size
theorem original_view_from_source (matrix:System C.ι C.m) (o:List C.ι) (raw:List RawLine)
    (ep:C.problem=matrix) (eo:C.order=o) (has:linesView raw=namedView matrix o) :
    linesView raw=namedView C.problem C.order := by rw [ep,eo]; exact has
#print axioms OriginalLPFacts.from_source
#print axioms original_view_from_source
end KiwiLean.R412.BitWork
