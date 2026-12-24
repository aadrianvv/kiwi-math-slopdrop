module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignTropicalTransversal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid
open scoped Classical BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem transversal_euler_zero_of_coloop (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (M : Matroid E) {e : E} (hc : M.IsColoop e)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, if indepFaces M T then 1 else 0)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = if indepFaces M S then 1 else 0)
    (T : Finset E) : (∑ S : Finset E, if F S (T ∩ S) then (-1:ℤ)^S.card else 0) = 0 := by
  have K (r : ℕ) : concentratedCochain (stageFace F ∅ T) (stageFace_down hF ∅ T) r := by
    apply stage_concentrated_at_empty F hF (fun S => if indepFaces M S then 1 else 0) h₀ h₁ r
    intro V
    apply concentrated_family_congr (stageFace_full_eq_indep F M
      (fun S => h₁ S Finset.univ (Finset.subset_univ S)) V).symm (indepFaces_down M) _ r
    have cone (S : Finset E) (hS : indepFaces M S) : indepFaces M (insert e S) := by
      simpa [indepFaces] using hc.insert_indep_of_indep hS
    exact ⟨fun _ => coloop_cochains_exact_zero _ _ e cone,
      fun n _ => coloop_cochains_exact_positive _ _ e cone n⟩
  have hcard : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have h1 := euler_sign_of_concentrated (stageFace_down hF ∅ T) 1 hcard (K 1)
  have h0 := euler_sign_of_concentrated (stageFace_down hF ∅ T) 0 (Nat.zero_le _) (K 0)
  rw [grouped_face_euler] at h1 h0
  have hp : (∑ S : Finset E, if stageFace F ∅ T S then (-1:ℤ)^S.card else 0)=0 := by
    norm_num only [pow_zero,pow_one,one_mul] at h1 h0
    linarith
  simpa [stageFace,liveFiber] using hp

theorem transversal_avoidance_zero_of_coloop
    (F : Finset E → Finset E → Prop) (M : Matroid E) {e : E} (hc : M.IsColoop e)
    (w : Finset (Bool × E) → ℚ)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (hI : ∀ S T, indepFaces M S → T ⊆ S → F S T)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if indepFaces M U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i))))
    (T : Finset E) :
    (∑ Q : Finset (Bool × E), w Q *
      (if Disjoint (Finset.univ.image (transversalLabel T)) Q then 1 else 0)) = 0 := by
  rw [← signed_choice_sum_eq_avoidance F w hDemand T]
  have h₀ := fiberCount_empty_eq_independent_subsets F (indepFaces M) w hzero hDemand hK
  exact_mod_cast transversal_euler_zero_of_coloop F hF M hc h₀
    (fiberCount_full_eq_independent F _ hI h₀) T

open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid

theorem tropical_transversal_euler_zero_of_coloop {n : ℕ} (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    {e : Fin (n+1)} (hc : (diagonalDilworth M (fun i _=>hnl i)).IsColoop e)
    (T : Finset (Fin (n+1))) :
    stableMixedEuler M w₁ w₂ ∅ (Finset.univ.image (transversalLabel T)) = 0 := by
  obtain ⟨R,_,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  let l : Fin (n+1) → ℝ := fun _=>-R
  let u : Fin (n+1) → ℝ := fun _=>R
  let P := RawTropicalProfiles w₁ w₂ l u
  let : Fintype P := Fintype.ofFinite P
  let tag := rawChartTag M w₁ w₂ l u
  let wt := rawChartWeight w₁ w₂ l u
  let weight (Q : Finset (Bool × Fin (n+1))) : ℚ := ∑ i : P, if tag i=Q then wt i else 0
  let I (Q : Finset (Fin (n+1))) := (diagonalDilworth M (fun i _=>hnl i)).Indep (Q : Set (Fin (n+1)))
  let A := Finset.univ.image (transversalLabel T)
  have heuler : stableMixedEuler M w₁ w₂ ∅ A =
      ∑ Q : Finset (Bool × Fin (n+1)), weight Q * (if Disjoint A Q then 1 else 0) := by
    rw [←tag_weight_partition tag wt, ←stableMixedEuler_from_box M w₁ w₂ l u hcap]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.empty_subset,true_and]
    exact mul_comm _ _
  rw [show Finset.univ.image (transversalLabel T) = A from rfl, heuler]
  refine transversal_avoidance_zero_of_coloop (tropicalAllowed M w₁ w₂)
    (diagonalDilworth M (fun i _=>hnl i)) hc weight
    (tropicalAllowed_erase M w₁ w₂) (tropicalAllowed_of_independent M w₁ w₂ hnl hgen) ?_ ?_ ?_ T
  · intro Q hQ
    have H := hQ
    unfold tagCover at H
    push Not at H
    obtain ⟨a,ht,hf⟩ := H
    have ht' : (true,a)∈Finset.univ\Q := by simp [ht]
    have hf' : (false,a)∈Finset.univ\Q := by simp [hf]
    have V := (stableMixedEuler_from_box M w₁ w₂ l u hcap Q (Finset.univ\Q)).trans
        (stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl a) Q (Finset.univ\Q) ht' hf')
    refine Eq.trans ?_ V
    apply Finset.sum_congr rfl
    intro i _
    change (if tag i=Q then wt i else 0) =
      (if Q⊆tag i ∧ Disjoint (Finset.univ\Q) (tag i) then (1:ℚ) else 0)*wt i
    simp only [exact_tag_capture_condition]
    split <;> simp_all
  · intro U V hV
    let B := trueChoice U V
    have E := rawDemand_euler_exact M w₁ w₂ l u B
    have capE := hcap B
    change (rawDemand M w₁ w₂ l u B).Nonempty ↔ (globalRawDemand M w₁ w₂ B).Nonempty at capE
    change (if tropicalAllowed M w₁ w₂ U V then (1:ℚ) else 0) =
      ∑ Q : Finset (Bool×Fin (n+1)),weight Q*(if B⊆Q then 1 else 0)
    rw [←tag_weight_partition tag wt]
    simp only [tropicalAllowed,hV,true_and]
    calc
      _ = ∑ i : P,(if B⊆tag i then (1:ℚ) else 0)*wt i := by
        change (if (globalRawDemand M w₁ w₂ B).Nonempty then (1:ℚ) else 0) = _
        simpa only [capE] using E.symm
      _ = _ := Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  · intro X
    have E := raw_coarsened_euler_independence M w₁ w₂ l u hnl hgen hcap X
    change (∑ Q : Finset (Bool×Fin (n+1)), weight Q*coarseTagProduct X Q) =
      ∑ U : Finset (Fin (n+1)), (if I U then 1 else 0)*faceKTerm X U
    rw [←tag_weight_partition tag wt]
    exact E


#print axioms tropical_transversal_euler_zero_of_coloop
#print axioms transversal_euler_zero_of_coloop
#print axioms transversal_avoidance_zero_of_coloop
end KiwiLean.Speyer.Structure.Cells
