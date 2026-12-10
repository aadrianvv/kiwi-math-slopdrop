import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open Set
namespace KiwiLean.Wave1_1
variable {I J : Type*} [LinearOrder I]

theorem strip_card_lt {V W : Finset I} {a : I} (ha : a ∈ V) (hn : a ∉ W) :
    (V ∩ W).card < V.card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun e =>
    hn ((Finset.mem_inter.mp (e ▸ ha)).2)⟩

/-- The pulling complex determined by a global vertex order and a fixed
family of ambient supporting sections. Empty simplices are retained. -/
def pullComplex (A : J → Finset I) (V : Finset I) : Set (Finset I) :=
  if h : V.Nonempty then
    let a := V.min' h
    {σ | σ ⊆ {a} ∨ ∃ j : J,
      if _hj : a ∉ A j then ∃ τ ∈ pullComplex A (V ∩ A j), σ ⊆ insert a τ else False}
  else {∅}
termination_by V.card
decreasing_by exact strip_card_lt (Finset.min'_mem V h) _hj

theorem mem_pullComplex_nonempty (A : J → Finset I) (V : Finset I) (h : V.Nonempty) (σ : Finset I) :
    σ ∈ pullComplex A V ↔ σ ⊆ {V.min' h} ∨
      ∃ j, V.min' h ∉ A j ∧ ∃ τ ∈ pullComplex A (V ∩ A j), σ ⊆ insert (V.min' h) τ := by
  rw [pullComplex]
  simp only [dite_eq_left h,mem_ofPred_eq]
  apply or_congr_right
  apply exists_congr
  intro j
  by_cases H : V.min' h ∉ A j <;> simp [H]

@[simp] theorem pullComplex_empty (A : J → Finset I) : pullComplex A ∅ = {∅} := by
  rw [pullComplex]; simp

@[simp] theorem empty_mem_pullComplex (A : J → Finset I) (V : Finset I) :
    ∅ ∈ pullComplex A V := by
  obtain rfl | h := V.eq_empty_or_nonempty
  · simp
  · exact (mem_pullComplex_nonempty A V h _).mpr (Or.inl (Finset.empty_subset _))

theorem pullComplex_downward (A : J → Finset I) {V σ τ : Finset I}
    (hτ : τ ∈ pullComplex A V) (hστ : σ ⊆ τ) : σ ∈ pullComplex A V := by
  obtain rfl | h := V.eq_empty_or_nonempty
  · have he : τ = ∅ := by simpa using hτ
    simpa [he] using hστ
  · rw [mem_pullComplex_nonempty A V h] at hτ ⊢
    rcases hτ with h1 | ⟨i,hi,T,hT,hsub⟩
    · exact Or.inl (hστ.trans h1)
    · exact Or.inr ⟨i,hi,T,hT,hστ.trans hsub⟩

theorem pullComplex_vertices (A : J → Finset I) {V σ : Finset I}
    (hσ : σ ∈ pullComplex A V) : σ ⊆ V := by
  obtain rfl | h := V.eq_empty_or_nonempty
  · simpa using hσ
  rw [mem_pullComplex_nonempty A V h] at hσ
  rcases hσ with h1 | ⟨j,hj,T,hT,hsub⟩
  · exact h1.trans (Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _))
  · exact hsub.trans (Finset.insert_subset_iff.mpr ⟨Finset.min'_mem _ _,
      (pullComplex_vertices A hT).trans Finset.inter_subset_left⟩)
termination_by V.card
decreasing_by exact strip_card_lt (Finset.min'_mem V h) hj

private theorem inter_inter_shuffle (V W U : Finset I) : (V ∩ W) ∩ U = (V ∩ U) ∩ W := by
  ext x
  simp only [Finset.mem_inter]
  tauto

/-- Pulling commutes with every restriction to an ambient support.
No geometric assumptions are needed for this compatibility law. -/
theorem pullComplex_restrict (A : J → Finset I) (V : Finset I) (j : J) (σ : Finset I) :
    σ ∈ pullComplex A (V ∩ A j) ↔ σ ∈ pullComplex A V ∧ σ ⊆ A j := by
  obtain rfl | h := V.eq_empty_or_nonempty
  · simp only [Finset.empty_inter,pullComplex_empty,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨h,h.symm ▸ Finset.empty_subset _⟩,And.left⟩
  let a := V.min' h
  have ha : a ∈ V := Finset.min'_mem _ _
  rw [mem_pullComplex_nonempty A V h σ]
  by_cases haj : a ∈ A j
  · have hVj : (V ∩ A j).Nonempty := ⟨a,Finset.mem_inter.mpr ⟨ha,haj⟩⟩
    have hjmin : (V ∩ A j).min' hVj = a := by
      refine (Finset.min'_le _ _ (Finset.mem_inter.mpr ⟨ha,haj⟩)).antisymm ?_
      exact Finset.min'_le _ _ (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
    rw [mem_pullComplex_nonempty A _ hVj σ,hjmin]
    change (σ ⊆ {a} ∨ _) ↔ (σ ⊆ {a} ∨ _) ∧ σ ⊆ A j
    constructor
    · rintro (hσ | ⟨i,hi,T,hT,hσ⟩)
      · exact ⟨Or.inl hσ,hσ.trans (Finset.singleton_subset_iff.mpr haj)⟩
      · rw [inter_inter_shuffle] at hT
        have H := (pullComplex_restrict A (V ∩ A i) j T).mp hT
        exact ⟨Or.inr ⟨i,hi,T,H.1,hσ⟩,hσ.trans (Finset.insert_subset_iff.mpr ⟨haj,H.2⟩)⟩
    · rintro ⟨hσ,hAj⟩
      rcases hσ with hσ | ⟨i,hi,T,hT,hσ⟩
      · exact Or.inl hσ
      · have hTi := pullComplex_downward A hT (Finset.inter_subset_left (s₁ := T) (s₂ := A j))
        have HT := (pullComplex_restrict A (V ∩ A i) j (T ∩ A j)).mpr ⟨hTi,Finset.inter_subset_right⟩
        rw [inter_inter_shuffle] at HT
        refine Or.inr ⟨i,hi,T ∩ A j,HT,?_⟩
        intro x hx
        rcases Finset.mem_insert.mp (hσ hx) with rfl | H
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨H,hAj hx⟩)
  · change σ ∈ pullComplex A (V ∩ A j) ↔ (σ ⊆ {a} ∨ _) ∧ σ ⊆ A j
    constructor
    · intro hσ
      exact ⟨Or.inr ⟨j,haj,σ,hσ,Finset.subset_insert _ _⟩,
        (pullComplex_vertices A hσ).trans Finset.inter_subset_right⟩
    · rintro ⟨hσ,hAj⟩
      rcases hσ with hσ | ⟨i,hi,T,hT,hσ⟩
      · have Hem : σ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by
          have He := Finset.mem_singleton.mp (hσ hx)
          exact haj (He ▸ hAj hx))
        rw [Hem]
        exact empty_mem_pullComplex A _
      · have Hsub : σ ⊆ T := by
          intro x hx
          rcases Finset.mem_insert.mp (hσ hx) with h | ht
          · have Hx := hAj hx
            rw [h] at Hx
            exact (haj Hx).elim
          · exact ht
        have H₁ := pullComplex_downward A hT Hsub
        have H₂ := (pullComplex_restrict A (V ∩ A i) j σ).mpr ⟨H₁,hAj⟩
        rw [inter_inter_shuffle] at H₂
        exact ((pullComplex_restrict A (V ∩ A j) i σ).mp H₂).1
termination_by V.card
decreasing_by
  all_goals first | exact strip_card_lt ha hi | exact strip_card_lt ha haj

#print axioms pullComplex_restrict
end KiwiLean.Wave1_1
