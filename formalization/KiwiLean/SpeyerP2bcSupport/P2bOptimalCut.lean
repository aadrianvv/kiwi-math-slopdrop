module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalExpectedRigidity

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

theorem optimal_base_has_label_level (M : Matroid E) (w p : E→ℝ) {B : Set E}
    (hB : M.IsBase B)
    (hmax : ∀ A,M.IsBase A→baseScore (fun i=>p i+w i) A≤baseScore (fun i=>p i+w i) B)
    {i : E} (hi : i∈tropicalLabel M w p) :
    ∃ j∈B,p j+w j=p i+w i := by
  by_cases h : i∈B
  · exact ⟨i,h,rfl⟩
  let C := M.fundCircuit i B
  have hC : M.IsCircuit C := hB.fundCircuit_isCircuit hi.1 h
  have hiC : i∈C := M.mem_fundCircuit _ _
  have hn : ¬C\{i}⊆higherCoordinates M w p i := fun hs =>
    hi.2 (M.closure_subset_closure hs (hC.mem_closure_sdiff_singleton_of_mem hiC))
  obtain ⟨j,hj,jn⟩ := not_subset.mp hn
  have hjB : j∈B := (M.fundCircuit_sdiff_eq_inter h ▸ hj : j∈C∩B).2
  have hle : p j+w j≤p i+w i := by
    by_contra! h
    exact jn ⟨hB.subset_ground hjB,h⟩
  have H := hmax _ (fundCircuit_exchange_base M hB hi.1 h hjB hj.1)
  rw [finite_base_score_add _ (fun h'=>h h'.1),←finite_base_score_prior (fun j=>p j+w j) hjB] at H
  exact ⟨j,hjB,by linarith⟩

theorem optimal_base_higher_cut_closure (M : Matroid E) (s : E→ℝ) {B : Set E}
    (hB : M.IsBase B) (hmax : ∀ A,M.IsBase A→baseScore s A≤baseScore s B) (t : ℝ) :
    M.closure {i | i∈B ∧ t<s i}=M.closure {i | i∈M.E ∧ t<s i} := by
  apply subset_antisymm
  · exact M.closure_subset_closure (fun _ h=>⟨hB.subset_ground h.1,h.2⟩)
  · refine (M.closure_subset_closure (Y:=M.closure {i | i∈B ∧ t<s i}) ?_).trans ?_
    rotate_left
    · rw [M.closure_closure]
    intro i hi
    by_cases h : i∈B
    · exact M.mem_closure_of_mem' (show i∈{i | i∈B ∧ t<s i} from ⟨h,hi.2⟩) hi.1
    let C := M.fundCircuit i B
    have hC : M.IsCircuit C := hB.fundCircuit_isCircuit hi.1 h
    have hiC : i∈C := M.mem_fundCircuit _ _
    apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem hiC)
    intro j hj
    have hjB : j∈B := (M.fundCircuit_sdiff_eq_inter h ▸ hj : j∈C∩B).2
    have H := hmax _ (fundCircuit_exchange_base M hB hi.1 h hjB hj.1)
    rw [finite_base_score_add _ (fun h'=>h h'.1),←finite_base_score_prior s hjB] at H
    exact ⟨hjB,hi.2.trans_le (by linarith)⟩

#print axioms optimal_base_has_label_level
#print axioms optimal_base_higher_cut_closure
end KiwiLean.Speyer.Structure.Penultimate
