import KiwiLean.R011Induction
import KiwiLean.R011Attainment

namespace KiwiLean.R011
open Finset

/-- The sharp product bound for two families with constant cross intersection. -/
theorem acz_intersection (n t : ℕ) (ht : t ≤ n) :
    IsGreatest {p : ℚ | ∃ A B : Finset (Finset (Fin n)), Cross A B t ∧
      p = (A.card : ℚ)*B.card} (opt n t) := by
  constructor
  · obtain ⟨m,hm,eq⟩ := opt_attain ht
    obtain ⟨A,B,h,size⟩ := attainable n t m (by omega)
    refine ⟨A,B,h,eq.trans ?_⟩
    exact_mod_cast size.symm
  · rintro p ⟨A,B,h,rfl⟩
    have ha : OnGround univ A := fun _ _ => subset_univ _
    have hb : OnGround univ B := fun _ _ => subset_univ _
    simpa only [card_univ,Fintype.card_fin] using (acz_bound ha hb h).1

private theorem card_complements {n : ℕ} (A : Finset (Finset (Fin n))) :
    (A.image (fun a => aᶜ)).card = A.card := by
  apply card_image_of_injective
  exact fun a b eq => by simpa using congrArg (fun s : Finset (Fin n) => sᶜ) eq

/-- The original constant-union formulation follows by complementing both families. -/
theorem acz_union (n δ : ℕ) (hd : δ ≤ n) :
    IsGreatest {p : ℚ | ∃ A B : Finset (Finset (Fin n)),
      (∀ a ∈ A, ∀ b ∈ B, (a ∪ b).card = δ) ∧ p = (A.card : ℚ)*B.card} (opt n (n-δ)) := by
  obtain ⟨⟨A,B,h,eq⟩,upper⟩ := acz_intersection n (n-δ) (by omega)
  constructor
  · refine ⟨A.image (fun a => aᶜ),B.image (fun b => bᶜ),?_,?_⟩
    · intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      rw [← compl_inter,card_compl,Fintype.card_fin,h u hu v hv]
      omega
    · rw [card_complements,card_complements,eq]
  · rintro p ⟨C,D,hp,rfl⟩
    apply upper
    refine ⟨C.image (fun a => aᶜ),D.image (fun b => bᶜ),?_,?_⟩
    · intro a ha b hb
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      rw [← compl_union,card_compl,Fintype.card_fin,hp u hu v hv]
    · rw [card_complements,card_complements]

#print axioms acz_intersection
#print axioms acz_union

end KiwiLean.R011
