module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignStage
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignEulerRank

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem stageFace_full_eq_indep (F : Finset E → Finset E → Prop)
    (M : Matroid E)
    (H : ∀ S, fiberCount F Finset.univ S = if indepFaces M S then 1 else 0)
    (T : Finset E) : stageFace F Finset.univ T = indepFaces M := by
  funext S; apply propext
  have K : fiberCount F Finset.univ S = if stageFace F Finset.univ T S then 1 else 0 := by
    have z (U : Finset E) : U \ Finset.univ = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ U)
    simp only [fiberCount,stageFace,z,Finset.powerset_empty,Finset.sum_singleton,Finset.empty_inter]
  rw [H] at K
  by_cases a : indepFaces M S <;> by_cases b : stageFace F Finset.univ T S <;> simp_all

theorem transversal_concentrated (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (M : Matroid E)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, if indepFaces M T then 1 else 0)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = if indepFaces M S then 1 else 0)
    (T : Finset E) : concentratedCochain (stageFace F ∅ T)
      (stageFace_down hF ∅ T) M.eRank.toNat := by
  apply stage_concentrated_at_empty F hF (fun S => if indepFaces M S then 1 else 0) h₀ h₁
  intro T
  have K := stageFace_full_eq_indep F M (fun S => h₁ S Finset.univ (Finset.subset_univ S)) T
  exact concentrated_family_congr K.symm _ _ _ (matroid_indep_cochains_concentrated M)

theorem euler_sign_of_concentrated {A : Finset E → Prop}
    (da : ∀ {S T}, T ⊆ S → A S → A T) (r : ℕ)
    (hr : r ≤ Fintype.card E) (h : concentratedCochain A da r) :
    0 ≤ (-1:ℤ)^r * (∑ i ∈ Finset.range (Fintype.card E+1),
      (-1:ℤ)^i * (Fintype.card (FacesAt A i) : ℤ)) := by
  let V := FaceCochain A
  let d := faceCochainD A da
  have H := signed_sum_of_exact_away V d (Fintype.card E+1) r (by omega)
  rw [show (∑ i ∈ Finset.range (Fintype.card E+1),
          (-1:ℤ)^i * (Fintype.card (FacesAt A i) : ℤ)) =
        ∑ i ∈ Finset.range (Fintype.card E+1),
          (-1:ℤ)^i * (Module.finrank (ZMod 2) (V i) : ℤ) from by
          simp only [V,FaceCochain,Module.finrank_fintype_fun_eq_card]]
  apply H
  · have no : IsEmpty (FacesAt A (Fintype.card E+1)) := ⟨fun S => by
      have K := Finset.card_le_univ S.val
      rw [S.property.2] at K
      omega⟩
    change (Module.finrank (ZMod 2) (d (Fintype.card E)).range : ℤ) = 0
    have Hle := Submodule.finrank_le (d (Fintype.card E)).range
    have hz : Module.finrank (ZMod 2) (V (Fintype.card E+1)) = 0 := by
      simp only [V,FaceCochain,Module.finrank_fintype_fun_eq_card,Fintype.card_eq_zero]
    rw [hz] at Hle
    simpa using Nat.eq_zero_of_le_zero Hle
  · intro i x hx
    obtain ⟨b,rfl⟩ := hx
    exact LinearMap.mem_ker.mpr (faceCochainD_square_zero A da i b)
  · exact fun hn => h.1 hn.symm
  · exact fun i _ hn => h.2 i hn

omit [DecidableEq E] in
theorem grouped_face_euler (A : Finset E → Prop) :
    (∑ i ∈ Finset.range (Fintype.card E+1), (-1:ℤ)^i * (Fintype.card (FacesAt A i) : ℤ)) =
    ∑ S : Finset E, if A S then (-1:ℤ)^S.card else 0 := by
  let L : Finset (Finset E) := Finset.univ.filter A
  have H := Finset.sum_fiberwise_of_maps_to
    (s:=L) (t:=Finset.range (Fintype.card E+1)) (g:=Finset.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))
    (fun S => (-1:ℤ)^S.card)
  rw [← Finset.sum_filter, ← H]
  apply Finset.sum_congr rfl
  intro i _
  have K : (L.filter fun S => S.card = i).card = Fintype.card (FacesAt A i) := by
    rw [Fintype.card_subtype]
    simp only [L, Finset.filter_filter]
  rw [← K]
  calc
    _ = ∑ _S ∈ L.filter (fun S => S.card = i), (-1:ℤ)^i := by
      simp [mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S h
      rw [(Finset.mem_filter.mp h).2]

theorem transversal_euler_sign (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (M : Matroid E) (hr : M.eRank.toNat ≤ Fintype.card E)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, if indepFaces M T then 1 else 0)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = if indepFaces M S then 1 else 0)
    (T : Finset E) : 0 ≤ (-1:ℤ)^M.eRank.toNat *
      (∑ S : Finset E, if F S (T ∩ S) then (-1:ℤ)^S.card else 0) := by
  have H := euler_sign_of_concentrated (stageFace_down hF ∅ T) _ hr
    (transversal_concentrated F hF M h₀ h₁ T)
  rw [grouped_face_euler] at H
  simpa [stageFace,liveFiber] using H

#print axioms transversal_euler_sign
#print axioms transversal_concentrated
#print axioms euler_sign_of_concentrated
end KiwiLean.Speyer.Structure.Cells
