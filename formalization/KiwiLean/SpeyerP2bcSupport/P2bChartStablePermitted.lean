module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignTropicalTransversal
public import KiwiLean.SpeyerP2bcSupport.P2bChartAllowedRestriction

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

noncomputable def chartTagEmbedding {n : ℕ} (T : Finset (Fin n)) : Fin n ↪ Bool×Fin n :=
  ⟨transversalLabel T,fun _ _ h=>congrArg Prod.snd h⟩

theorem chartTag_map {n : ℕ} (T S : Finset (Fin n)) :
    S.map (chartTagEmbedding T) = trueChoice S (S∩T) := by
  ext a
  obtain ⟨b,i⟩ := a
  rw [Finset.mem_map]
  change (∃ a∈S,(decide (a∈T),a)=(b,i)) ↔ _
  cases b <;> simp [trueChoice,Finset.mem_image]

theorem chart_powerset_map {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : U ↪ V) (S : Finset U) :
    (S.map f).powerset = S.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  ext Y
  constructor
  · intro hm
    have H := Finset.mem_powerset.mp hm
    let X := Y.preimage (f : U→V) f.injective.injOn
    have K : X.map f=Y := by
      ext y
      constructor
      · intro hh
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hh
        exact Finset.mem_preimage.mp hi
      · intro hh
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (H hh)
        exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr hh,rfl⟩
    exact Finset.mem_map.mpr ⟨X,Finset.mem_powerset.mpr
      (Finset.map_subset_map.mp (K.symm ▸ H)),K⟩
  · intro hm
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hm
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hX))

theorem chart_stable_signedPermitted {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (T S : Finset (Fin n)) :
    stableMixedEuler M w₁ w₂ ∅ (S.map (chartTagEmbedding T)) =
      (signedPermittedCount S (fun X=>tropicalAllowed M w₁ w₂ X (X∩T)) : ℚ) := by
  rw [stableMixedEuler,chart_powerset_map,Finset.sum_map]
  unfold signedPermittedCount permitted
  rw [Finset.sum_filter,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro X _
  change ((-1:ℚ)^(X.map (chartTagEmbedding T)).card *
    stableDemandIndicator M w₁ w₂ (∅ ∪ X.map (chartTagEmbedding T))) = _
  rw [Finset.card_map,Finset.empty_union,chartTag_map,stableDemandIndicator]
  by_cases H : (globalRawDemand M w₁ w₂ (trueChoice X (X∩T))).Nonempty <;>
    simp [tropicalAllowed, Finset.inter_subset_left, H]

#print axioms chart_stable_signedPermitted
end KiwiLean.Speyer.Structure.Cells
