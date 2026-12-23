import KiwiLean.R412.SearchPlotBase

/-! The upper bound on the number of oriented tracks is a count of the
fixed used-host incidence diagram. It need not unfold a physical plot or
guess its degree parameter by unifying large typeclass enumerations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 55000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h)
private theorem sameCount {A : Type} {i j : Fintype A} {b : ℕ} (H : @Fintype.card A i≤b) :
    @Fintype.card A j≤b := by cases Subsingleton.elim i j; exact H

theorem trackCount : Fintype.card (Posts.TraceSlots P.diagram P.w P.short) ≤ directions h := by
  have cap : Fintype.card (Fin P.v)+3*Fintype.card (Fin P.e)≤h := by
    simpa only [Fintype.card_fin] using P.budget
  have H := P.diagram.track_cap P.w P.short (h := h) cap
  exact sameCount H

#print axioms trackCount
end KiwiLean.R412.Routing.Diagram.Search.Physical
