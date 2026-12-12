module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignEndpoints
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignTransversal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem transversal_euler_sign_from_numerator
    (F : Finset E → Finset E → Prop) (M : Matroid E)
    (w : Finset (Bool × E) → ℚ)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (hI : ∀ S T, indepFaces M S → T ⊆ S → F S T)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if indepFaces M U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i))))
    (T : Finset E) : 0 ≤ (-1:ℤ)^M.eRank.toNat *
      (∑ S : Finset E, if F S (T ∩ S) then (-1:ℤ)^S.card else 0) := by
  obtain ⟨B,hB⟩ := M.exists_isBase
  have hr : M.eRank.toNat ≤ Fintype.card E := by
    rw [rankNat_from_base M hB]
    rw [Set.ncard_eq_toFinset_card]
    exact Finset.card_le_univ _
  have h₀ := fiberCount_empty_eq_independent_subsets F (indepFaces M) w hzero hDemand hK
  exact transversal_euler_sign F hF M hr h₀ (fiberCount_full_eq_independent F _ hI h₀) T

def transversalLabel (T : Finset E) (i : E) : Bool × E := (decide (i ∈ T),i)

omit [Fintype E] in
theorem transversal_choice_image (S T : Finset E) :
    trueChoice S (T ∩ S) = S.image (transversalLabel T) := by
  ext a
  obtain ⟨b,i⟩ := a
  cases b <;> by_cases hi : i ∈ T <;>
    simp [trueChoice, transversalLabel, hi, Finset.mem_image, and_comm]

theorem alternating_allowed_tag_sum (T : Finset E) (Q : Finset (Bool × E)) :
    (∑ S : Finset E, (-1:ℚ)^S.card * (if trueChoice S (T ∩ S) ⊆ Q then 1 else 0)) =
    if Disjoint (Finset.univ.image (transversalLabel T)) Q then 1 else 0 := by
  let f (i : E) : ℚ := if transversalLabel T i ∈ Q then -1 else 0
  have P := Finset.prod_add f (fun _ : E => (1:ℚ)) Finset.univ
  simp only [Finset.prod_const_one,mul_one,Finset.powerset_univ] at P
  have eq (S : Finset E) : ∏ i ∈ S, f i =
      (-1:ℚ)^S.card * (if trueChoice S (T ∩ S) ⊆ Q then 1 else 0) := by
    simp only [transversal_choice_image, Finset.image_subset_iff]
    by_cases h : ∀ i ∈ S, transversalLabel T i ∈ Q
    · rw [ite_eq_left h,mul_one,← Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi => ite_eq_left (h i hi))
    · push Not at h
      obtain ⟨i,hi,hn⟩ := h
      rw [Finset.prod_eq_zero hi (ite_eq_right hn),
        ite_eq_right (fun k => hn (k i hi)),mul_zero]
  simp only [eq] at P
  rw [← P]
  by_cases h : Disjoint (Finset.univ.image (transversalLabel T)) Q
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    have H := Finset.disjoint_left.mp h (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    simp [f,H]
  · rw [ite_eq_right h]
    have H : ¬ ∀ i : E, transversalLabel T i ∉ Q := by
      intro hall
      apply h
      exact Finset.disjoint_left.mpr (fun x hx => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact hall i)
    push Not at H
    obtain ⟨i,hi⟩ := H
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])

theorem signed_choice_sum_eq_avoidance
    (F : Finset E → Finset E → Prop)
    (w : Finset (Bool × E) → ℚ)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (T : Finset E) :
    (∑ S : Finset E, if F S (T ∩ S) then (-1:ℚ)^S.card else 0) =
    ∑ Q : Finset (Bool × E), w Q *
      (if Disjoint (Finset.univ.image (transversalLabel T)) Q then 1 else 0) := by
  calc
    _ = ∑ S : Finset E, (-1:ℚ)^S.card *
      (∑ Q : Finset (Bool × E), w Q*(if trueChoice S (T ∩ S) ⊆ Q then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← hDemand _ _ Finset.inter_subset_right]
      split <;> simp
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Q _
      rw [← alternating_allowed_tag_sum T Q, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring

theorem transversal_avoidance_sign_from_numerator
    (F : Finset E → Finset E → Prop) (M : Matroid E)
    (w : Finset (Bool × E) → ℚ)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (hI : ∀ S T, indepFaces M S → T ⊆ S → F S T)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if indepFaces M U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i))))
    (T : Finset E) : 0 ≤ (-1:ℚ)^M.eRank.toNat *
      (∑ Q : Finset (Bool × E), w Q *
      (if Disjoint (Finset.univ.image (transversalLabel T)) Q then 1 else 0)) := by
  rw [← signed_choice_sum_eq_avoidance F w hDemand T]
  exact_mod_cast transversal_euler_sign_from_numerator F M w hF hI hzero hDemand hK T

#print axioms transversal_euler_sign_from_numerator
#print axioms signed_choice_sum_eq_avoidance
#print axioms transversal_avoidance_sign_from_numerator
end KiwiLean.Speyer.Structure.Cells
