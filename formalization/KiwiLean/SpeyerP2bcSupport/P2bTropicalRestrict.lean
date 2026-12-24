module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalConvex

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

omit [Finite E] in
theorem tropical_label_restrict (M : Matroid E) (w p : E→ℝ) {C : Set E} (hC : C⊆M.E)
    {i : E} (hi : i∈C) (hL : i∈tropicalLabel M w p) :
    i∈tropicalLabel (M ↾ C) w p := by
  refine ⟨by simpa only [restrict_ground_eq] using hi,?_⟩
  intro hn
  rw [M.restrict_closure_eq (fun _ h=>by simpa only [restrict_ground_eq] using h.1) hC] at hn
  have H : higherCoordinates (M ↾ C) w p i⊆higherCoordinates M w p i := by
    intro j hj
    exact ⟨hC (by simpa only [restrict_ground_eq] using hj.1),hj.2⟩
  exact hL.2 (M.closure_subset_closure H hn.1)

end KiwiLean.Speyer.Structure.Penultimate
