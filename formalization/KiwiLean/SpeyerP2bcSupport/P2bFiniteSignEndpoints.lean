module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignInjectivity

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators Classical
variable {E : Type*} [Fintype E] [DecidableEq E]

def trueChoice (S T : Finset E) : Finset (Bool × E) :=
  T.image (fun i => (true,i)) ∪ (S \ T).image (fun i => (false,i))

def tagDouble (Q : Finset (Bool × E)) (i : E) : Prop :=
  (true,i) ∈ Q ∧ (false,i) ∈ Q

def tagCover (Q : Finset (Bool × E)) : Prop :=
  ∀ i : E, (true,i) ∈ Q ∨ (false,i) ∈ Q

omit [Fintype E] in
theorem choice_subset (S T : Finset E) (Q : Finset (Bool × E)) :
    trueChoice S T ⊆ Q ↔ (∀ i ∈ T, (true,i) ∈ Q) ∧ (∀ i ∈ S \ T, (false,i) ∈ Q) := by
  simp only [trueChoice,Finset.union_subset_iff,Finset.image_subset_iff]

omit [Fintype E] in
theorem choice_sum (S : Finset E) (Q : Finset (Bool × E)) :
    (∑ T ∈ S.powerset, if trueChoice S T ⊆ Q then (1:ℚ) else 0) =
      ∏ i ∈ S, ((if (true,i) ∈ Q then 1 else 0)+(if (false,i) ∈ Q then 1 else 0)) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  by_cases a : ∀ i ∈ T, (true,i) ∈ Q
  · have A : (∏ i ∈ T, if (true,i)∈Q then (1:ℚ) else 0) = 1 := by
      exact Finset.prod_eq_one (fun i hi=>ite_eq_left (a i hi))
    rw [A,one_mul]
    by_cases b : ∀ i ∈ S \ T, (false,i) ∈ Q
    · rw [ite_eq_left ((choice_subset S T Q).mpr ⟨a,b⟩)]
      exact (Finset.prod_eq_one (fun i hi=>ite_eq_left (b i hi))).symm
    · push Not at b
      obtain ⟨i,hi,hn⟩ := b
      rw [Finset.prod_eq_zero hi (ite_eq_right hn),ite_eq_right (fun k=>hn ((choice_subset S T Q).mp k |>.2 i hi))]
  · push Not at a
    obtain ⟨i,hi,hn⟩ := a
    rw [Finset.prod_eq_zero hi (ite_eq_right hn),zero_mul,
      ite_eq_right (fun k=>hn ((choice_subset S T Q).mp k |>.1 i hi))]

noncomputable def testX (S : Finset E) (i : E) : ℚ := if i∈S then 1/2 else 0

theorem scale_test_face (S U : Finset E) :
    (2:ℚ)^S.card*((∏ i ∈ U,testX S i)*(∏ i ∈ Finset.univ \ U,(1-testX S i))) =
      (if U ⊆ S then 1 else 0) := by
  by_cases h : U ⊆ S
  · have H : (∏ i ∈ U,testX S i)=(1/2:ℚ)^U.card := by
      rw [←Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi=>ite_eq_left (h hi))
    have L : (∏ i ∈ Finset.univ \ U,(1-testX S i))=(1/2:ℚ)^(S \ U).card := by
      have K : (Finset.univ \ U).filter (fun i=>i∈S) = S \ U := by
        ext i; simp [and_comm]
      calc
        _ = ∏ i ∈ Finset.univ \ U, (if i∈S then (1:ℚ)/2 else 1) := by
          exact Finset.prod_congr rfl (fun i _ => by by_cases hi : i∈S <;> norm_num [testX,hi])
        _ = ∏ _i ∈ (Finset.univ \ U).filter (fun i=>i∈S), (1:ℚ)/2 := by
          simp only [Finset.prod_filter]
        _ = _ := by rw [K,Finset.prod_const]
    rw [H,L,←pow_add,Finset.card_sdiff_of_subset h,ite_eq_left h,
      Nat.add_sub_of_le (Finset.card_le_card h),←mul_pow]
    norm_num
  · obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp h
    rw [Finset.prod_eq_zero hi (ite_eq_right hin),zero_mul,mul_zero,ite_eq_right h]

noncomputable def coarseEval (X : E → ℚ) (Q : Finset (Bool × E)) : ℚ :=
  ∏ i : E, ((if (true,i)∈Q then 1 else 1-X i)*(if (false,i)∈Q then 1 else 1-X i))

theorem scale_test_tag (S : Finset E) (Q : Finset (Bool × E)) (hc : tagCover Q) :
    (2:ℚ)^S.card * coarseEval (testX S) Q =
      ∑ T ∈ S.powerset, if trueChoice S T ⊆ Q then 1 else 0 := by
  let f (i : E) : ℚ :=
    (if (true,i)∈Q then 1 else 1-testX S i)*(if (false,i)∈Q then 1 else 1-testX S i)
  have f₀ (i : E) (h : i ∉ S) : f i = 1 := by
    simp [f,testX,h]
  have F : coarseEval (testX S) Q = ∏ i ∈ S, f i := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    exact f₀ i hi
  rw [F,←Finset.prod_const,←Finset.prod_mul_distrib,choice_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rcases hc i with h|h
  · by_cases hf : (false,i)∈Q <;> norm_num [f,testX,hi,h,hf]
  · by_cases ht : (true,i)∈Q <;> norm_num [f,testX,hi,h,ht]

omit [Fintype E] in
theorem fiberCount_empty_eq_choices (F : Finset E → Finset E → Prop) (S : Finset E) :
    fiberCount F ∅ S = ∑ T ∈ S.powerset, if F S T then 1 else 0 := by
  simp [fiberCount,liveFiber]

/-- At the single point X = 1/2 on S and 0 elsewhere, the coarsened
numerator, scaled by 2^|S|, counts the allowed colorings of S. -/
theorem fiberCount_empty_eq_independent_subsets
    (F : Finset E → Finset E → Prop) (I : Finset E → Prop)
    (w : Finset (Bool × E) → ℚ)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if I U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i))))
    (S : Finset E) :
    fiberCount F ∅ S = ∑ T ∈ S.powerset, if I T then 1 else 0 := by
  rw [fiberCount_empty_eq_choices]
  have HL : (2:ℚ)^S.card*(∑ Q : Finset (Bool × E),w Q*coarseEval (testX S) Q) =
      ∑ T∈S.powerset, if F S T then 1 else 0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ Q : Finset (Bool × E), w Q*(∑ T ∈ S.powerset, if trueChoice S T ⊆ Q then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro Q _
        by_cases hc : tagCover Q
        · rw [←scale_test_tag S Q hc]; ring
        · simp [hzero Q hc]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun T hT => (hDemand S T (Finset.mem_powerset.mp hT)).symm)
  have HR : (2:ℚ)^S.card*(∑ U : Finset E, (if I U then 1 else 0)*
         ((∏ i∈U,testX S i)*(∏ i∈Finset.univ \ U,(1-testX S i)))) =
      ∑ T∈S.powerset, if I T then 1 else 0 := by
    rw [Finset.mul_sum]
    have K : S.powerset=(Finset.univ : Finset (Finset E)).filter (fun T=>T⊆S) := by ext; simp
    rw [K,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    rw [mul_left_comm,scale_test_face]
    by_cases h : U ⊆ S <;> simp [h]
  have eq := HL.symm.trans ((congrArg (fun q : ℚ => (2:ℚ)^S.card*q) (hK (testX S))).trans HR)
  exact_mod_cast eq
omit [Fintype E] in
theorem fiberCount_full_eq_independent (F : Finset E → Finset E → Prop)
    (I : Finset E → Prop) (hI : ∀ S T, I S → T ⊆ S → F S T)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, if I T then 1 else 0)
    (S J : Finset E) (hJ : S ⊆ J) :
    fiberCount F J S = if I S then 1 else 0 := by
  have K : fiberCount F J S = if ∀ T∈S.powerset, F S T then 1 else 0 := by
    have hs : S \ J = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hJ
    simp only [fiberCount,liveFiber,hs,Finset.inter_eq_left.mpr hJ, Finset.powerset_empty, Finset.sum_singleton,Finset.empty_union]
  rw [K]
  by_cases h : I S
  · have H : ∀ T∈S.powerset, F S T := fun T hT => hI S T h (Finset.mem_powerset.mp hT)
    rw [ite_eq_left H, ite_eq_left h]
  · have H : ¬∀ T∈S.powerset, F S T := by
      intro hall
      have eq := (fiberCount_empty_eq_choices F S).symm.trans (h₀ S)
      have hs := Finset.mem_powerset_self S
      have lt : (∑ T ∈ S.powerset, if I T then (1:ℤ) else 0) <
          ∑ T ∈ S.powerset, (1:ℤ) := by
        apply Finset.sum_lt_sum
        · intro T _; split <;> omega
        · exact ⟨S,hs,by simp [h]⟩
      have eq' : (∑ T ∈ S.powerset, if F S T then (1:ℤ) else 0) =
          ∑ T ∈ S.powerset, (1:ℤ) :=
        Finset.sum_congr rfl (fun T hT=>ite_eq_left (hall T hT))
      linarith
    rw [ite_eq_right H, ite_eq_right h]

theorem tropical_fibers_injective_from_numerator
    (F : Finset E → Finset E → Prop) (I : Finset E → Prop)
    (w : Finset (Bool × E) → ℚ)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (hI : ∀ S T, I S → T ⊆ S → F S T)
    (hzero : ∀ Q, ¬tagCover Q → w Q = 0)
    (hDemand : ∀ S T, T⊆S →
      (if F S T then 1 else 0) = ∑ Q : Finset (Bool × E), w Q*(if trueChoice S T ⊆ Q then 1 else 0))
    (hK : ∀ X : E → ℚ, (∑ Q : Finset (Bool × E),w Q*coarseEval X Q) =
       ∑ U : Finset E, (if I U then 1 else 0)*
         ((∏ i∈U,X i)*(∏ i∈Finset.univ \ U,(1-X i))))
    {J S T : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J)
    (hT : T ⊆ S \ insert e J) (h : liveFiber F J (S.erase e) T) :
    liveFiber F J S T ∨ liveFiber F J S (insert e T) := by
  let c (U : Finset E) : ℤ := if I U then 1 else 0
  have h₀ := fiberCount_empty_eq_independent_subsets F I w hzero hDemand hK
  exact no_double_killed_fiber F hF c h₀ (fiberCount_full_eq_independent F I hI h₀) he hj hT h

#print axioms tropical_fibers_injective_from_numerator
#print axioms choice_sum
#print axioms scale_test_face
#print axioms fiberCount_empty_eq_independent_subsets
end KiwiLean.Speyer.Structure.Cells
