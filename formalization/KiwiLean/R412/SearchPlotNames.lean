import KiwiLean.R412.SearchPlotBase

/-! Terrain proofs use arbitrary edge alphabets, hence classical decisions
on equality when they form their directed long-end type. Choosing the very
same representation on the specialized finite tile diagram avoids accidental
changes of its dependent records. The executable raw ray type is distinct. -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.PlotNames

abbrev finiteRays {E : Type} [Fintype E] (S : Finset E) : Fintype (Rays S) := inferInstance
abbrev equalRays {E : Type} (S : Finset E) : DecidableEq (Rays S) := inferInstance

scoped instance (priority := 2500) physicalFinite {n : ℕ} (S : Finset (Fin n)) :
    Fintype (Rays (Incisions.intact S)) := finiteRays _
scoped instance (priority := 2500) physicalEquality {n : ℕ} (S : Finset (Fin n)) :
    DecidableEq (Rays (Incisions.intact S)) := equalRays _

end KiwiLean.R412.Routing.Diagram.Search.PlotNames
