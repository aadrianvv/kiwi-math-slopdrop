import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchMetadataAxisBuild
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook
open ForestMeter
theorem physical_names {A:Type} [DecidableEq A] (b:FinBook A):
    (physicalRange b.data.length).1=b.data.map b.equiv.symm:=by
  rw [physicalRange_val]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_finRange,List.getElem_map]
  apply b.equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl
#print axioms physical_names
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.FinBook
