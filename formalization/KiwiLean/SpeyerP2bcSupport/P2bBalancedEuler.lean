module

public import KiwiLean.SpeyerP2bcSupport.P2bChartColoopZero

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Matroid
open scoped Classical BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def signedFaceCount (F : Finset E → Prop) : ℤ :=
  ∑ S : Finset E, if F S then (-1:ℤ)^S.card else 0

theorem signedFaceCount_cone_zero (F : Finset E → Prop)
    (down : ∀ {S T}, T⊆S → F S → F T) (e : E)
    (cone : ∀ S, F S → F (insert e S)) : signedFaceCount F=0 := by
  have K (r : ℕ) : concentratedCochain F down r :=
    ⟨fun _ => coloop_cochains_exact_zero F down e cone,
      fun n _=>coloop_cochains_exact_positive F down e cone n⟩
  have hcard : 1≤Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  have H := euler_sign_of_concentrated down 1 hcard (K 1)
  have H' := euler_sign_of_concentrated down 0 (Nat.zero_le _) (K 0)
  rw [grouped_face_euler] at H H'
  change 0 ≤ (-1:ℤ)^1 * signedFaceCount F at H
  change 0 ≤ (-1:ℤ)^0 * signedFaceCount F at H'
  norm_num only [pow_zero,pow_one,one_mul] at H H'
  linarith

omit [DecidableEq E] in
theorem signedFaceCount_add_eq_inter_plus_union (F G : Finset E → Prop) :
    signedFaceCount F+signedFaceCount G =
      signedFaceCount (interFamily F G)+signedFaceCount (unionFamily F G) := by
  unfold signedFaceCount
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hf : F S <;> by_cases hg : G S <;> simp [hf,hg,interFamily,unionFamily]

theorem signed_stage_pair_equals_next (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S⊆J → fiberCount F J S = c S)
    (J T : Finset E) (e : E) (hj : e∉J) (ht : e∉T) :
    signedFaceCount (stageFace F J T) + signedFaceCount (stageFace F J (insert e T)) =
      signedFaceCount (stageFace F (insert e J) T) := by
  rw [signedFaceCount_add_eq_inter_plus_union,←stageFace_eq_inter F J T e hj ht]
  rw [signedFaceCount_cone_zero _ (unionFamily_down (stageFace_down hF J T)
    (stageFace_down hF J (insert e T))) e (stageFace_union_cone F hF c h₀ h₁ J T e hj ht),add_zero]

theorem signed_stage_total_equals_full (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S⊆J → fiberCount F J S = c S) :
    (∑ T : Finset E, signedFaceCount (stageFace F ∅ T)) =
      signedFaceCount (stageFace F Finset.univ ∅) := by
  have H (R : Finset E) : (∑ T ∈ R.powerset, signedFaceCount (stageFace F (Finset.univ\R) T)) =
      signedFaceCount (stageFace F Finset.univ ∅) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert e R he ih =>
      let J : Finset E := Finset.univ\insert e R
      have hj : e∉J := by simp [J]
      have hJT : insert e J = Finset.univ\R := by
        ext t; by_cases h : t=e
        · subst t; simp [J,he]
        · simp [J,h]
      have hd : Disjoint R.powerset (R.powerset.image (insert e)) := by
        apply Finset.disjoint_left.mpr
        intro T hT hh
        obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hh
        exact he ((Finset.mem_powerset.mp hT) (Finset.mem_insert_self _ _))
      simp only [Finset.powerset_insert]
      rw [Finset.sum_union hd,Finset.sum_image]
      · rw [←Finset.sum_add_distrib]
        have W (T : Finset E) (hT : T∈R.powerset) :
            signedFaceCount (stageFace F J T) + signedFaceCount (stageFace F J (insert e T)) =
              signedFaceCount (stageFace F (Finset.univ\R) T) := by
          rw [←hJT]
          exact signed_stage_pair_equals_next F hF c h₀ h₁ J T e hj
            (fun ht => he (Finset.mem_powerset.mp hT ht))
        rw [Finset.sum_congr rfl W,ih]
      · intro A hA B hB eq
        have hneA := fun h => he (Finset.mem_powerset.mp hA h)
        have hneB := fun h => he (Finset.mem_powerset.mp hB h)
        exact (Finset.erase_insert hneA).symm.trans ((congrArg (fun S : Finset E => S.erase e) eq).trans (Finset.erase_insert hneB))
  simpa only [Finset.powerset_univ,Finset.sdiff_self] using H Finset.univ

theorem transversal_avoidance_total_equals_indep
    (F : Finset E → Finset E → Prop) (M : Matroid E)
    (w : Finset (Bool × E) → ℚ)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (hI : ∀ S T, indepFaces M S → T ⊆ S → F S T)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if indepFaces M U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i)))) :
    (∑ T : Finset E, ∑ Q : Finset (Bool × E), w Q *
      (if Disjoint (Finset.univ.image (transversalLabel T)) Q then 1 else 0)) =
    ∑ S : Finset E, if indepFaces M S then (-1:ℚ)^S.card else 0 := by
  simp_rw [←signed_choice_sum_eq_avoidance F w hDemand]
  have h₀ := fiberCount_empty_eq_independent_subsets F (indepFaces M) w hzero hDemand hK
  have h₁ := fiberCount_full_eq_independent F _ hI h₀
  have H := signed_stage_total_equals_full F hF (fun S => if indepFaces M S then 1 else 0) h₀ h₁
  rw [stageFace_full_eq_indep F M (fun S => h₁ S Finset.univ (Finset.subset_univ S)) ∅] at H
  have H' : (∑ T : Finset E, ∑ S : Finset E, if F S (T∩S) then (-1:ℤ)^S.card else 0) =
      ∑ S : Finset E, if indepFaces M S then (-1:ℤ)^S.card else 0 := by
    simpa [signedFaceCount,stageFace,liveFiber] using H
  exact_mod_cast H'

#print axioms transversal_avoidance_total_equals_indep
#print axioms signed_stage_total_equals_full
#print axioms signed_stage_pair_equals_next
end KiwiLean.Speyer.Structure.Cells
