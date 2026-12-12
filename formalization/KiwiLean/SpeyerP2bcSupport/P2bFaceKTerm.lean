module

public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]

noncomputable def faceKTerm (X : U→R) (F : Finset U) : R :=
  (∏ x∈F,X x)*(∏ x∈Finset.univ\F,(1-X x))

end KiwiLean.Speyer.Structure.Cells
