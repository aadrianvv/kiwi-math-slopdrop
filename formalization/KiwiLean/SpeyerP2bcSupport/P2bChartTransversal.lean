module

public import KiwiLean.SpeyerP2bcSupport.P2bChartCoefficient

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

theorem chart_full_transversal {n : ℕ} (A : Finset (Bool×Fin n)) (hc : A.card=n)
    (h : ∀ i, ¬ ((true,i)∈A ∧ (false,i)∈A)) :
    A = Finset.univ.image (fun i=> (decide ((true,i)∈A),i)) := by
  have I : Set.InjOn Prod.snd (A : Set (Bool×Fin n)) := by
    rintro ⟨b,i⟩ h₁ ⟨c,j⟩ h₂ h₃
    change i=j at h₃
    subst j
    cases b <;> cases c
    · rfl
    · exact False.elim (h i ⟨h₂,h₁⟩)
    · exact False.elim (h i ⟨h₁,h₂⟩)
    · rfl
  have K : (A.image Prod.snd).card=n := (Finset.card_image_of_injOn I).trans hc
  have U : A.image Prod.snd=Finset.univ := Finset.eq_univ_of_card _ (by simpa using K)
  ext a
  obtain ⟨b,i⟩ := a
  have pot : ∃ q ∈ A, q.2=i := Finset.mem_image.mp (U.symm ▸ Finset.mem_univ i)
  have e : (b,i) ∈ Finset.image (fun j=> (decide ((true,j)∈A),j)) Finset.univ ↔
      b=decide ((true,i)∈A) := by
    rw [Finset.mem_image]
    simp only [Finset.mem_univ,true_and,Prod.mk.injEq]
    exact ⟨fun ⟨_,hb,hj⟩=>hj ▸ hb.symm,fun hb=>⟨i,hb.symm,rfl⟩⟩
  rw [e]
  cases b
  · rw [eq_comm,decide_eq_false_iff_not]
    exact ⟨fun hf ht=>h i ⟨ht,hf⟩,fun ht=>by
      obtain ⟨⟨c,j⟩,hj,e⟩ := pot
      change j=i at e
      subst j
      cases c
      · exact hj
      · exact False.elim (ht hj)⟩
  · rw [eq_comm,decide_eq_true_eq]

#print axioms chart_full_transversal
end KiwiLean.Speyer.Structure.Cells
