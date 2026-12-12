module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalHolster

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type}

theorem closure_of_complete_threshold_cut (M : Matroid E) {B : Set E} (hb : B⊆M.E) (p q w : E→ℝ)
    (hq : ∀ i∈B,q i=p i)
    (cover : ∀ i∈M.E, i∉B → i∈M.closure {j | j∈B ∧ q i+w i≤p j+w j}) (t : ℝ) :
    M.closure {i | i∈M.E ∧ t<q i+w i}=M.closure {i | i∈B ∧ t<p i+w i} := by
  apply subset_antisymm
  · refine (M.closure_subset_closure (Y := M.closure {i | i∈B ∧ t<p i+w i}) ?_).trans ?_
    rotate_left
    · rw [M.closure_closure]
    intro i hi
    by_cases h : i∈B
    · apply M.mem_closure_of_mem'
      · exact ⟨h,by simpa only [hq i h] using hi.2⟩
    · apply M.closure_subset_closure _ (cover i hi.1 h)
      intro j hj
      exact ⟨hj.1,hi.2.trans_le hj.2⟩
  · apply M.closure_subset_closure
    intro i hi
    exact ⟨hb hi.1,by simpa only [hq i hi.1] using hi.2⟩

theorem diagonal_basis_tropical_full_support [Fintype E] (M : Matroid E)
    (hNL : ∀ i∈M.E,M.IsNonloop i) {B : Set E} (hB : (diagonalDilworth M hNL).IsBase B)
    (w₁ w₂ : E→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) :
    ∃ q : E→ℝ,
      tropicalLabel M w₁ q∩tropicalLabel M w₂ q=B ∧
      tropicalLabel M w₁ q∪tropicalLabel M w₂ q=M.E := by
  have Bsub : B⊆M.E := hB.subset_ground
  have Bsp := diagonal_basis_spans_original M hNL hB
  have hI := (diagonalDilworth_indep M hNL B).mp hB.indep
  obtain ⟨p,hp⟩ := diagonalIndependent_tropical_realization M hI w₁ w₂
  have h₁ (i : E) (hi : i∈M.E\B) := finite_spanning_threshold M (B:=B) (fun j=>p j+w₁ j)
    (hNL i hi.1) ((by simpa only [Bsp.closure_eq] using hi.1))
  have h₂ (i : E) (hi : i∈M.E\B) := finite_spanning_threshold M (B:=B) (fun j=>p j+w₂ j)
    (hNL i hi.1) ((by simpa only [Bsp.closure_eq] using hi.1))
  choose t₁ t₁s t₁n using h₁
  choose t₂ t₂s t₂n using h₂
  let q (i : E) := if hi : i∈M.E\B then min (t₁ i hi-w₁ i) (t₂ i hi-w₂ i) else p i
  have qB : ∀ i∈B,q i=p i := by
    intro i hi
    have H : i∉M.E\B := fun g=>g.2 hi
    exact dite_eq_right H
  have cover₁ : ∀ i∈M.E, i∉B → i∈M.closure {j | j∈B ∧ q i+w₁ i≤p j+w₁ j} := by
    intro i hi hn
    have H : i∈M.E\B := ⟨hi,hn⟩
    have hq : q i+w₁ i≤t₁ i H := by
      have K := min_le_left (t₁ i H-w₁ i) (t₂ i H-w₂ i)
      dsimp [q]; rw [dite_eq_left H]; linarith
    have hs : {j | j∈B ∧ t₁ i H≤p j+w₁ j} ⊆ {j | j∈B ∧ q i+w₁ i≤p j+w₁ j} :=
      fun _ hx=>⟨hx.1,hq.trans hx.2⟩
    exact M.closure_subset_closure hs (t₁s i H)
  have cover₂ : ∀ i∈M.E, i∉B → i∈M.closure {j | j∈B ∧ q i+w₂ i≤p j+w₂ j} := by
    intro i hi hn
    have H : i∈M.E\B := ⟨hi,hn⟩
    have hq : q i+w₂ i≤t₂ i H := by
      have K := min_le_right (t₁ i H-w₁ i) (t₂ i H-w₂ i)
      dsimp [q]; rw [dite_eq_left H]; linarith
    have hs : {j | j∈B ∧ t₂ i H≤p j+w₂ j} ⊆ {j | j∈B ∧ q i+w₂ i≤p j+w₂ j} :=
      fun _ hx=>⟨hx.1,hq.trans hx.2⟩
    exact M.closure_subset_closure hs (t₂s i H)
  have E₁ := closure_of_complete_threshold_cut M Bsub p q w₁ qB cover₁
  have E₂ := closure_of_complete_threshold_cut M Bsub p q w₂ qB cover₂
  have sub : B⊆tropicalLabel M w₁ q∩tropicalLabel M w₂ q := by
    intro i hi
    have R (w : E→ℝ)
        (Eq : ∀ t, M.closure {i | i∈M.E ∧ t<q i+w i}=M.closure {i | i∈B ∧ t<p i+w i})
        (hh : i∈tropicalLabel M w p) : i∈tropicalLabel M w q := by
      refine ⟨Bsub hi,?_⟩
      intro N
      change i∈M.closure {j | j∈M.E ∧ (q i+w i) < q j+w j} at N
      rw [Eq,qB i hi] at N
      have hs : {j | j∈B ∧ p i+w i<p j+w j} ⊆ {j | j∈M.E ∧ p i+w i<p j+w j} :=
        fun _ h=>⟨Bsub h.1,h.2⟩
      exact hh.2 (M.closure_subset_closure hs N)
    exact ⟨R w₁ E₁ (hp hi).1,R w₂ E₂ (hp hi).2⟩
  have I := tropical_double_is_dilworth_independent M w₁ w₂ q hgen
  have eq := hB.eq_of_subset_indep ((diagonalDilworth_indep M hNL _).mpr I) sub
  refine ⟨q,eq.symm,subset_antisymm ?_ ?_⟩
  · rintro i (hi|hi) <;> exact hi.1
  · intro i hi
    by_cases h : i∈B
    · exact Or.inl (sub h).1
    have H : i∈M.E\B := ⟨hi,h⟩
    rcases le_total (t₁ i H-w₁ i) (t₂ i H-w₂ i) with hq|hq
    · left
      refine ⟨hi,?_⟩
      intro N
      change i∈M.closure {j | j∈M.E ∧ (q i+w₁ i) < q j+w₁ j} at N
      rw [E₁,show q i+w₁ i=t₁ i H by dsimp [q]; rw [dite_eq_left H,min_eq_left hq]; ring] at N
      exact t₁n i H N
    · right
      refine ⟨hi,?_⟩
      intro N
      change i∈M.closure {j | j∈M.E ∧ (q i+w₂ i) < q j+w₂ j} at N
      rw [E₂,show q i+w₂ i=t₂ i H by dsimp [q]; rw [dite_eq_left H,min_eq_right hq]; ring] at N
      exact t₂n i H N

#print axioms diagonal_basis_tropical_full_support
end KiwiLean.Speyer.Structure.Penultimate
