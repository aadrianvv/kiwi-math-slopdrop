import KiwiLean.R412.SearchPanelForms
import KiwiLean.R412.SearchStarPanel
import KiwiLean.R412.CatalogueMenu

/-! No per-trial panel oracle: every actual catalogue pick is in the finite
fixed-host book up to relabeling, with vertex allowance the number of host
nodes, edge allowance the number of host cells, and leaf allowance one more.
The only row-dependent field of a printed name is its calculated tag bit. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Terrain.Plot
open Adaptive
open Perturbation.Exact
variable {V E X Y C I : Type} [MetricSpace Y] {H : Diagram V E} {S : Finset E}
  {O : Host Y E} {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
  {T : H.Terrain S C O F d R} [Fintype E] [Fintype X] [Fintype V] [DecidableEq C] (P : T.Plot I)

theorem name_in_host_book (c : C) (a : (P.actualCatalogue.panel c).Pick) :
    PanelForms.Represented ((P.actualCatalogue.panel c).nameQ a)
      (Fintype.card V) (Fintype.card E) (Fintype.card E+1) := by
  let B := P.actualCatalogue.panel c
  let N := B.nameQ a
  let fV : Fintype N.V := Fintype.ofFinite (T.sectors.Nodes c)
  apply PanelForms.covers (A := N)
  · exact Fintype.card_le_of_injective (fun z : T.sectors.Nodes c => z.val) Subtype.val_injective
  · exact B.edge_count
  exact B.leaf_count

#print axioms name_in_host_book
end KiwiLean.R412.Routing.Diagram.Terrain.Plot
