module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalMaximalRealization

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type}

noncomputable def replaceTropicalCoordinate (p : E→ℝ) (i : E) (x : ℝ) : E→ℝ :=
  fun j=>if j=i then x else p j

theorem replaced_own_higher_coordinates (M : Matroid E) (w p : E→ℝ) (i : E) (x : ℝ) :
    higherCoordinates M w (replaceTropicalCoordinate p i x) i =
      {j | j∈M.E\{i} ∧ x+w i<p j+w j} := by
  ext j
  by_cases h : j=i
  · subst j; simp [higherCoordinates,replaceTropicalCoordinate]
  · simp [higherCoordinates,replaceTropicalCoordinate,h]

theorem unlabelled_fiber_is_open_ray (M : Matroid E) (w p : E→ℝ) {i : E} (hi : i∈M.E) {t : ℝ}
    (ht : i∈M.closure {j | j∈M.E\{i} ∧ t≤p j+w j})
    (hn : i∉M.closure {j | j∈M.E\{i} ∧ t<p j+w j}) (x : ℝ) :
    i∉tropicalLabel M w (replaceTropicalCoordinate p i x) ↔ x < t-w i := by
  change ¬(i∈M.E ∧ i∉M.closure (higherCoordinates M w (replaceTropicalCoordinate p i x) i)) ↔ _
  simp only [hi,true_and,not_not,replaced_own_higher_coordinates]
  constructor
  · intro H
    by_contra! h
    have le : t≤x+w i := by linarith
    have hs : {j | j∈M.E\{i} ∧ x+w i<p j+w j}⊆{j | j∈M.E\{i} ∧ t<p j+w j} :=
      fun _ hh=>⟨hh.1,le.trans_lt hh.2⟩
    exact hn (M.closure_subset_closure hs H)
  · intro h
    have q : x+w i<t := by linarith
    have hs : {j | j∈M.E\{i} ∧ t≤p j+w j}⊆{j | j∈M.E\{i} ∧ x+w i<p j+w j} :=
      fun _ hh=>⟨hh.1,q.trans_le hh.2⟩
    exact M.closure_subset_closure hs ht

theorem unlabelled_fiber_preserves_other_labels (M : Matroid E) (w p : E→ℝ)
    {i j : E} (hj : j≠i) {t x y : ℝ}
    (ht : i∈M.closure {j | j∈M.E\{i} ∧ t≤p j+w j}) (hx : x≤t-w i) (hy : y≤t-w i) :
    j∈tropicalLabel M w (replaceTropicalCoordinate p i x) ↔
      j∈tropicalLabel M w (replaceTropicalCoordinate p i y) := by
  let B := M.E\{i}
  have cut (z : ℝ) (hz : z≤t-w i) (r : ℝ) :
      M.closure {k | k∈M.E ∧ r < replaceTropicalCoordinate p i z k+w k} =
        M.closure {k | k∈B ∧ r<p k+w k} := by
    refine closure_of_complete_threshold_cut M sdiff_subset p (replaceTropicalCoordinate p i z) w ?_ ?_ r
    · intro k hk; exact ite_eq_right hk.2
    · intro k hk hn
      have hh : k=i := by
        by_contra ne
        exact hn ⟨hk,ne⟩
      subst k
      have hq : replaceTropicalCoordinate p i z i+w i≤t := by
        simp [replaceTropicalCoordinate]
        linarith
      have hS : {k | k∈B ∧ t≤p k+w k}⊆{k | k∈B ∧ replaceTropicalCoordinate p i z i+w i≤p k+w k} :=
        fun _ hh=>⟨hh.1,hq.trans hh.2⟩
      exact M.closure_subset_closure hS ht
  change (j∈M.E ∧ j∉M.closure {k | k∈M.E ∧
    replaceTropicalCoordinate p i x j+w j < replaceTropicalCoordinate p i x k+w k}) ↔
    (j∈M.E ∧ j∉M.closure {k | k∈M.E ∧
      replaceTropicalCoordinate p i y j+w j < replaceTropicalCoordinate p i y k+w k})
  rw [cut x hx,cut y hy]
  simp only [replaceTropicalCoordinate,ite_eq_right hj]

#print axioms unlabelled_fiber_is_open_ray
#print axioms unlabelled_fiber_preserves_other_labels
end KiwiLean.Speyer.Structure.Penultimate
