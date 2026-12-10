module

public import KiwiLean.Wave50_8Support.Wave50_8InclusionExclusion
public import Mathlib.Data.Finset.Preimage

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Wave50_8

theorem ribbon_signed_exact_count
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (I : Finset α) (allowed : α → Prop) [DecidablePred allowed]
    (K : Finset β) (e : β ↪ α) (hK : I.filter allowed = K.map e)
    (value : Finset α → ℤ) (P : Finset γ) (cut : γ → Finset β)
    (hVal : ∀ J ⊆ K, value (J.map e) = ((P.filter (fun p => cut p ⊆ J)).card:ℤ)) :
    (∑ J ∈ I.powerset, (-1:ℤ)^(I.card-J.card) *
        (if ∀ j ∈ J, allowed j then value J else 0)) =
      (-1:ℤ)^(I.card-K.card) * ((P.filter (fun p => cut p = K)).card:ℤ) := by
  classical
  rw [prune_ribbon_cuts,hK]
  rw [Finset.card_map] 
  congr 1
  have H :
      (∑ J ∈ K.powerset, (-1:ℤ)^(K.card-J.card) *
        ((P.filter (fun p => cut p ⊆ J)).card:ℤ)) =
      ∑ J ∈ (K.map e).powerset, (-1:ℤ)^(K.card-J.card) * value J := by
    refine Finset.sum_bij (fun J _ => J.map e) ?_ ?_ ?_ ?_
    · intro J hJ
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hJ))
    · intro J _ J' _ h
      exact (Finset.mapEmbedding e).injective h
    · intro J hJ
      have hh := Finset.mem_powerset.mp hJ
      refine ⟨J.preimage e e.injective.injOn,Finset.mem_powerset.mpr (Finset.preimage_subset hh),?_⟩
      ext a
      simp only [Finset.mem_map,Finset.mem_preimage]
      constructor
      · rintro ⟨b,hb,rfl⟩
        exact hb
      · intro ha
        obtain ⟨b,_,hbe⟩ := Finset.mem_map.mp (hh ha)
        exact ⟨b,hbe ▸ ha,hbe⟩
    · intro J hJ
      rw [Finset.card_map,hVal J (Finset.mem_powerset.mp hJ)]
  rw [← H,exact_cut_count_from_contained]

#print axioms ribbon_signed_exact_count
end KiwiLean.Wave50_8
