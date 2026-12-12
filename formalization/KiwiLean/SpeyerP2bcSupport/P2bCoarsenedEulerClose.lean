module

public import KiwiLean.SpeyerP2bcSupport.P2bCoarseTagAlgebra
public import KiwiLean.SpeyerP2bcSupport.P2bTropicalDoubleExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem global_double_demand_is_independent (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (hnl : ∀ i∈M.E,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (F : Finset (Fin n)) :
    (globalRawDemand M w₁ w₂ (doubleTags F)).Nonempty ↔ (diagonalDilworth M hnl).Indep (F : Set (Fin n)) := by
  rw [diagonalDilworth_indep M hnl,diagonalIndependent_iff_tropical_realization M (F : Set (Fin n)) w₁ w₂ hgen]
  have pointwise (p : Fin n→ℝ) :
      p∈globalRawDemand M w₁ w₂ (doubleTags F) ↔
        (F : Set (Fin n))⊆tropicalLabel M w₁ p∩tropicalLabel M w₂ p := by
    have E : doubleTags F=(F.image (fun i=>(true,i)))∪(F.image (fun i=>(false,i))) := rfl
    change (∀ x∈doubleTags F,x.2∈tropicalLabel M (if x.1 then w₁ else w₂) p) ↔ _
    rw [E]
    simp only [Finset.mem_union,Finset.mem_image]
    constructor
    · intro h i hi
      exact ⟨h (true,i) (Or.inl ⟨i,hi,rfl⟩),h (false,i) (Or.inr ⟨i,hi,rfl⟩)⟩
    · intro h x hx
      rcases hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact (h hi).1
      · exact (h hi).2
  exact exists_congr pointwise

/-- Identify the coarsened tropical numerator directly by Fubini on
the two-missing-label fibers. This does not assume maximal-face purity. -/
theorem raw_coarsened_euler_independence (M : Matroid (Fin (n+1)))
    (w₁ w₂ l u : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hCapture : rawCapturingBox M w₁ w₂ l u)
    (X : Fin (n+1)→ℚ) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    ∑ i : I,rawChartWeight w₁ w₂ l u i*coarseTagProduct X (rawChartTag M w₁ w₂ l u i) =
      ∑ F : Finset (Fin (n+1)),
        (if (diagonalDilworth M (fun i _=>hnl i)).Indep (F : Set (Fin (n+1))) then (1:ℚ) else 0) *
          faceKTerm X F := by
  intro I inst
  let : Fintype I := inst
  let T (i : I) := rawChartTag M w₁ w₂ l u i
  let W (i : I) := rawChartWeight w₁ w₂ l u i
  have Z (F : Finset (Bool×Fin (n+1))) :
      (∃ a,(true,a)∉F ∧ (false,a)∉F)→(∑ i,if T i=F then W i else 0)=0 := by
    rintro ⟨a,ht,hf⟩
    have ht' : (true,a)∈Finset.univ\F := by simp [ht]
    have hf' : (false,a)∈Finset.univ\F := by simp [hf]
    have V := (stableMixedEuler_from_box M w₁ w₂ l u hCapture F (Finset.univ\F)).trans
        (stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl a) F (Finset.univ\F) ht' hf')
    refine Eq.trans ?_ V
    apply Finset.sum_congr rfl
    intro i _
    change (if T i=F then W i else 0) =
      (if F⊆T i ∧ Disjoint (Finset.univ\F) (T i) then (1:ℚ) else 0)*W i
    have E := exact_tag_capture_condition F (T i)
    by_cases h : T i=F
    · rw [ite_eq_left h,ite_eq_left (E.mpr h),one_mul]
    · rw [ite_eq_right h,ite_eq_right (fun g=>h (E.mp g)),zero_mul]
  have E := exact_tag_zero_removes_missing X T W Z
  refine Eq.trans E ?_
  apply Finset.sum_congr rfl
  intro F _
  congr 1
  have H := rawDemand_euler_exact M w₁ w₂ l u (doubleTags F)
  refine Eq.trans H ?_
  let A : Prop := (rawDemand M w₁ w₂ l u (doubleTags F)).Nonempty
  let B : Prop := (diagonalDilworth M (fun i _=>hnl i)).Indep (F : Set (Fin (n+1)))
  have eq : A↔B := (hCapture _).trans (global_double_demand_is_independent M w₁ w₂ _ hgen F)
  by_cases H : A
  · have G : B := eq.mp H
    simpa only [A,B] using (show (if A then (1:ℚ) else 0)=(if B then 1 else 0) by rw [ite_eq_left H,ite_eq_left G])
  · have G : ¬B := fun h=>H (eq.mpr h)
    simpa only [A,B] using (show (if A then (1:ℚ) else 0)=(if B then 1 else 0) by rw [ite_eq_right H,ite_eq_right G])

#print axioms raw_coarsened_euler_independence
end KiwiLean.Speyer.Structure.Cells
