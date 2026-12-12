module

public import KiwiLean.SpeyerP2bcSupport.P2bFineEulerNumerator
public import KiwiLean.SpeyerP2bcSupport.P2bCoarseTagAlgebra
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCuts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem stable_transversal_euler_is_link (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1) → ℝ)
    (hnl : ∀ i, M.IsNonloop i) (A : Finset (Bool × Fin (n+1)))
    (hA : ∀ i, (true,i) ∈ A ↔ (false,i) ∉ A) :
    stableMixedEuler M w₁ w₂ ∅ A =
      ∑ H ∈ A.powerset, (-1:ℚ)^H.card *
        stableDemandIndicator M w₁ w₂ ((Finset.univ \ A) ∪ H) := by
  change stableMixedEuler M w₁ w₂ ∅ A =
    stableMixedEuler M w₁ w₂ (Finset.univ \ A) A
  obtain ⟨R,_,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  let l : Fin (n+1) → ℝ := fun _ => -R
  let u : Fin (n+1) → ℝ := fun _ => R
  rw [←stableMixedEuler_from_box M w₁ w₂ l u hcap ∅ A,
      ←stableMixedEuler_from_box M w₁ w₂ l u hcap (Finset.univ \ A) A]
  let I := RawTropicalProfiles w₁ w₂ l u
  let inst : Fintype I := Fintype.ofFinite I
  let tag := rawChartTag M w₁ w₂ l u
  let weight := rawChartWeight w₁ w₂ l u
  let f (T : Finset (Bool × Fin (n+1))) : ℚ := if Disjoint A T then 1 else 0
  let g (T : Finset (Bool × Fin (n+1))) : ℚ :=
    if Finset.univ \ A ⊆ T ∧ Disjoint A T then 1 else 0
  simp only [Finset.empty_subset, true_and]
  change (∑ i : I, f (tag i) * weight i) = ∑ i : I, g (tag i) * weight i
  have part (q : Finset (Bool × Fin (n+1)) → ℚ) :
      (∑ i : I,q (tag i)*weight i) =
        ∑ T : Finset (Bool × Fin (n+1)),q T * (∑ i : I, (if tag i=T then 1 else 0)*weight i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (tag i)]
    · simp
    · intro T _ h
      simp [Ne.symm h]
    · simp
  rw [part f,part g]
  apply Finset.sum_congr rfl
  intro T _
  by_cases ha : Disjoint A T
  · by_cases ht : Finset.univ \ A ⊆ T
    · simp only [f,g,ha,ht,true_and,ite_true]
    · have hmissing := Finset.not_subset.mp ht
      obtain ⟨⟨b,i⟩,hb,hi⟩ := hmissing
      have hnA := (Finset.mem_sdiff.mp hb).2
      have hpair : (true,i) ∉ T ∧ (false,i) ∉ T := by
        cases b
        · exact ⟨Finset.disjoint_left.mp ha ((hA i).mpr hnA),hi⟩
        · have hf : (false,i) ∈ A := by by_contra hf; exact hnA ((hA i).mpr hf)
          exact ⟨hi,Finset.disjoint_left.mp ha hf⟩
      have hz := stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl i) T
        (Finset.univ \ T) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpair.1⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpair.2⟩)
      have hz' := (stableMixedEuler_from_box M w₁ w₂ l u hcap T (Finset.univ \ T)).trans hz
      have hz'' : (∑ i : I, (if tag i=T then 1 else 0)*weight i) = 0 := by
        refine (Finset.sum_congr rfl ?_).trans hz'
        intro j _
        simp only [tag,weight,exact_tag_capture_condition]
      rw [hz'',mul_zero,mul_zero]
  · simp only [f,g,ha,and_false,ite_false]

theorem fineTropicalCoefficient_zero_without_avoiding_base
    (M : Matroid (Fin n)) (w₁ w₂ : Fin n → ℝ) (A : Finset (Bool × Fin n)) (b : Bool)
    (h : ¬ ∃ B, M.IsBase B ∧ ∀ i ∈ B, (b,i) ∉ A) :
    fineTropicalCoefficient M w₁ w₂ A = 0 := by
  unfold fineTropicalCoefficient
  obtain ⟨R,_,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  rw [←stableMixedEuler_from_box M w₁ w₂ _ _ hcap ∅ A]
  suffices H : ∀ s : RawTropicalProfiles w₁ w₂ (fun _ => -R) (fun _ => R),
      ¬ Disjoint A (rawChartTag M w₁ w₂ _ _ s) by
    simp only [Finset.empty_subset, true_and, H, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
  intro s hs
  let p := s.property.1.choose
  let w := if b then w₁ else w₂
  obtain ⟨B,hB,hopt⟩ := optimal_base_exists M (fun i => p i + w i)
  refine h ⟨B,hB,fun i hi hAi => Finset.disjoint_left.mp hs hAi ?_⟩
  exact (rawChartTag_exact M w₁ w₂ _ _ s s.property.1.choose_spec (b,i)).mpr
    (tropical_label_of_optimal_base M w p hB hopt hi)

#print axioms fineTropicalCoefficient_zero_without_avoiding_base
#print axioms stable_transversal_euler_is_link
end KiwiLean.Speyer.Structure.Cells
