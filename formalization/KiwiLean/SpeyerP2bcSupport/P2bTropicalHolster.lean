module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalDoubleExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

theorem finite_spanning_threshold (M : Matroid E) {B : Set E} (s : E→ℝ) {e : E}
    (hne : M.IsNonloop e) (h : e∈M.closure B) :
    ∃ t : ℝ, e∈M.closure {i | i∈B ∧ t≤ s i} ∧ e∉M.closure {i | i∈B ∧ t<s i} := by
  let V := {j | j∈B ∧ e∈M.closure {i | i∈B ∧ s j≤ s i}}
  let F := (Set.toFinite V).toFinset
  have H (X : Set E) (hn : X.Nonempty) : ∃ j∈X,∀ i∈X,s j≤ s i := by
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Set.toFinite X).toFinset s
      (by simpa only [Set.Finite.toFinset_nonempty])
    exact ⟨j,(Set.Finite.mem_toFinset _).mp hj,fun i hi=>hmin i ((Set.Finite.mem_toFinset _).mpr hi)⟩
  have nonempty (X : Set E) (hc : e∈M.closure X) : X.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hc
    exact hne.not_isLoop (isLoop_iff.mpr hc)
  have fne : F.Nonempty := by
    obtain ⟨j,hj,hmin⟩ := H B (nonempty B h)
    have hS : B⊆{i | i∈B ∧ s j≤ s i} := fun i hi=>⟨hi,hmin i hi⟩
    exact ⟨j,(Set.Finite.mem_toFinset _).mpr ⟨hj,M.closure_subset_closure hS h⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F s fne
  have hv : j∈V := (Set.Finite.mem_toFinset _).mp hj
  refine ⟨s j,hv.2,?_⟩
  intro hc
  let Y := {i | i∈B ∧ s j<s i}
  obtain ⟨k,hk,hmin⟩ := H Y (nonempty Y hc)
  have hS : Y⊆{i | i∈B ∧ s k≤ s i} := fun i hi=>⟨hi.1,hmin i hi⟩
  have hv' : k∈V := ⟨hk.1,M.closure_subset_closure hS hc⟩
  exact (not_le_of_gt hk.2) (hmax _ ((Set.Finite.mem_toFinset _).mpr hv'))

theorem diagonal_basis_spans_original (M : Matroid E) (hNL : ∀ i∈M.E,M.IsNonloop i)
    {B : Set E} (hB : (diagonalDilworth M hNL).IsBase B) :
    M.Spanning B := by
  refine (spanning_iff_ground_subset_closure (show B⊆M.E from hB.subset_ground)).mpr ?_
  intro e he
  obtain ⟨A,hA,hcl,_⟩ := diagonal_basis_covered_by_max_closures M hNL hB e he
  exact M.closure_subset_closure (mem_maxDiagonalBlocks.mp hA).1.1 hcl

#print axioms finite_spanning_threshold
end KiwiLean.Speyer.Structure.Penultimate
