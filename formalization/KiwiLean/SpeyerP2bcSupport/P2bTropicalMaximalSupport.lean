module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalMaximalRealization

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical

variable {E : Type} [Finite E]

theorem unlabelled_coordinate_can_be_added (M : Matroid E) (w₁ w₂ p : E→ℝ) {e : E}
    (he : e∈M.E) (hnl : M.IsNonloop e)
    (h₁ : e∉tropicalLabel M w₁ p) (h₂ : e∉tropicalLabel M w₂ p) :
    ∃ q : E→ℝ, tropicalLabel M w₁ p⊆tropicalLabel M w₁ q ∧
      tropicalLabel M w₂ p⊆tropicalLabel M w₂ q ∧ e∈tropicalLabel M w₁ q∪tropicalLabel M w₂ q := by
  let B := M.E \ {e}
  have get (w : E→ℝ) (h : e∉tropicalLabel M w p) :
      ∃ t : ℝ, e∈M.closure {i | i∈B ∧ t≤p i+w i} ∧
        e∉M.closure {i | i∈B ∧ t<p i+w i} := by
    have hc : e∈M.closure (higherCoordinates M w p e) := by
      by_contra hn
      exact h ⟨he,hn⟩
    have hs : higherCoordinates M w p e⊆B := by
      intro i hi
      have hh : i∈M.E ∧ p e+w e<p i+w i := hi
      refine ⟨hh.1,?_⟩
      intro eq
      have eq' : i=e := mem_singleton_iff.mp eq
      exact (lt_irrefl _) (by simpa only [eq'] using hh.2)
    exact finite_spanning_threshold M (fun j=>p j+w j) hnl (M.closure_subset_closure hs hc)
  obtain ⟨t₁,ht₁,hn₁⟩ := get w₁ h₁
  obtain ⟨t₂,ht₂,hn₂⟩ := get w₂ h₂
  let q (i : E) := if i=e then min (t₁-w₁ e) (t₂-w₂ e) else p i
  have qB : ∀ i∈B,q i=p i := by
    intro i hi
    have H : i≠e := fun H=>hi.2 (mem_singleton_iff.mpr H)
    simp [q,H]
  have cut (w : E→ℝ) (t : ℝ) (ht : e∈M.closure {i | i∈B ∧ t≤p i+w i})
      (hq : q e+w e≤t) (r : ℝ) :
      M.closure {i | i∈M.E ∧ r<q i+w i}=M.closure {i | i∈B ∧ r<p i+w i} := by
    apply closure_of_complete_threshold_cut M sdiff_subset p q w qB _ r
    intro i hi hn
    have H : i=e := by
      by_contra H
      exact hn ⟨hi,fun hh=>H (mem_singleton_iff.mp hh)⟩
    subst i
    have hs : {i | i∈B ∧ t≤p i+w i}⊆{i | i∈B ∧ q e+w e≤p i+w i} :=
      fun _ hh=>⟨hh.1,hq.trans hh.2⟩
    exact M.closure_subset_closure hs ht
  have mono (w : E→ℝ) (hn : e∉tropicalLabel M w p)
      (H : ∀ r, M.closure {i | i∈M.E ∧ r<q i+w i}=M.closure {i | i∈B ∧ r<p i+w i}) :
      tropicalLabel M w p⊆tropicalLabel M w q := by
    intro i hi
    have hiB : i∈B := ⟨hi.1,fun h=>hn ((mem_singleton_iff.mp h) ▸ hi)⟩
    refine ⟨hi.1,?_⟩
    intro hh
    change i∈M.closure {j | j∈M.E ∧ q i+w i<q j+w j} at hh
    rw [H,qB i hiB] at hh
    have hs : {j | j∈B ∧ p i+w i<p j+w j} ⊆ higherCoordinates M w p i :=
      fun _ hj=>⟨hj.1.1,hj.2⟩
    exact hi.2 (M.closure_subset_closure hs hh)
  have Q : q e=min (t₁-w₁ e) (t₂-w₂ e) := by simp [q]
  have hc₁ := cut w₁ t₁ ht₁ (by rw [Q]; have H := min_le_left (t₁-w₁ e) (t₂-w₂ e); linarith)
  have hc₂ := cut w₂ t₂ ht₂ (by rw [Q]; have H := min_le_right (t₁-w₁ e) (t₂-w₂ e); linarith)
  refine ⟨q,mono w₁ h₁ hc₁,mono w₂ h₂ hc₂,?_⟩
  rcases le_total (t₁-w₁ e) (t₂-w₂ e) with H|H
  · left
    refine ⟨he,?_⟩
    change e∉M.closure {i | i∈M.E ∧ q e+w₁ e<q i+w₁ i}
    rw [hc₁,show q e+w₁ e=t₁ by rw [Q,min_eq_left H]; ring]
    exact hn₁
  · right
    refine ⟨he,?_⟩
    change e∉M.closure {i | i∈M.E ∧ q e+w₂ e<q i+w₂ i}
    rw [hc₂,show q e+w₂ e=t₂ by rw [Q,min_eq_right H]; ring]
    exact hn₂

theorem maximal_labels_cover_ground (M : Matroid E) (w₁ w₂ p : E→ℝ)
    (hNL : ∀ i∈M.E,M.IsNonloop i)
    (hmax : ∀ q, tropicalLabel M w₁ p⊆tropicalLabel M w₁ q →
      tropicalLabel M w₂ p⊆tropicalLabel M w₂ q →
      tropicalLabel M w₁ q⊆tropicalLabel M w₁ p ∧ tropicalLabel M w₂ q⊆tropicalLabel M w₂ p) :
    tropicalLabel M w₁ p ∪ tropicalLabel M w₂ p=M.E := by
  refine subset_antisymm ?_ ?_
  · rintro i (hi|hi) <;> exact hi.1
  · intro e he
    by_contra h
    obtain ⟨q,h₁,h₂,H⟩ := unlabelled_coordinate_can_be_added M w₁ w₂ p he (hNL e he)
      (fun hh=>h (Or.inl hh)) (fun hh=>h (Or.inr hh))
    exact h (union_subset_union (hmax q h₁ h₂).1 (hmax q h₁ h₂).2 H)

#print axioms maximal_labels_cover_ground
end KiwiLean.Speyer.Structure.Penultimate
