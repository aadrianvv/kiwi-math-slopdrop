import Mathlib

/-! A first-excursion inequality with a varying terminal event. Using
one first crossing over *all* blocks, instead of summing per-block
bounds, avoids a union-bound loss equal to the mesh cardinality. -/
namespace KiwiLean.P5d
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

variable {Ω : Type} {n i : ℕ}

def firstHit (A : ℕ → Set Ω) (i : ℕ) := A i \ ⋃ j ∈ range i, A j

theorem firstHit_disjoint (A : ℕ → Set Ω) {i j : ℕ} (h : i ≠ j) :
    Disjoint (firstHit A i) (firstHit A j) := by
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hj.2 (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr h,hi.1⟩)
  · exact hi.2 (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr h,hj.1⟩)

theorem firstHit_cover (A : ℕ → Set Ω) (n : ℕ) :
    {ω | ∃ i ≤ n, ω ∈ A i} ⊆ ⋃ i ∈ range (n+1), firstHit A i := by
  rintro ω ⟨i,hi,hω⟩
  have he : ∃ j, ω ∈ A j := ⟨i,hω⟩
  refine Set.mem_iUnion₂.mpr ⟨Nat.find he,mem_range.mpr (by
    have := Nat.find_min' he hω
    omega),Nat.find_spec he,?_⟩
  intro hh
  obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp hh
  exact Nat.find_min he (mem_range.mp hj) hj'

variable [MeasurableSpace Ω]

theorem firstHit_measurable {A : ℕ → Set Ω} (h : ∀ j ≤ i, MeasurableSet (A j)) :
    MeasurableSet (firstHit A i) :=
  (h i le_rfl).diff ((range i).measurableSet_biUnion (fun j hj ↦ h j (mem_range.mp hj).le))

theorem first_crossing_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : ℕ → Set Ω} {F : Set Ω}
    (hA : ∀ i ≤ n, MeasurableSet (A i)) (hB : ∀ i ≤ n, MeasurableSet (B i))
    (hind : ∀ i ≤ n, IndepSet (firstHit A i) (B i) μ)
    (hprob : ∀ i ≤ n, 1/2 ≤ μ.real (B i))
    (hrescue : ∀ i ≤ n, A i ∩ B i ⊆ F) :
    μ.real {ω | ∃ i ≤ n, ω ∈ A i} ≤ 2 * μ.real F := by
  let D (i : ℕ) := firstHit A i ∩ B i
  have hd : Set.PairwiseDisjoint (↑(range (n+1)) : Set ℕ) D := by
    intro i _ j _ hij
    exact (firstHit_disjoint A hij).mono Set.inter_subset_left Set.inter_subset_left
  have hm (i : ℕ) (hi : i ∈ range (n+1)) : MeasurableSet (D i) := by
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (firstHit_measurable (fun j hj ↦ hA j (hj.trans hin))).inter (hB i hin)
  calc
    _ ≤ μ.real (⋃ i ∈ range (n+1), firstHit A i) :=
      measureReal_mono (firstHit_cover A n) (measure_ne_top _ _)
    _ ≤ ∑ i ∈ range (n+1), μ.real (firstHit A i) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range (n+1), 2 * μ.real (D i) := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : μ.real (D i) = μ.real (firstHit A i) * μ.real (B i) := by
        simp only [D,measureReal_def,(hind i hin).measure_inter_eq_mul,ENNReal.toReal_mul]
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (hprob i hin)
        (measureReal_nonneg (μ := μ) (s := firstHit A i))]
    _ = 2 * μ.real (⋃ i ∈ range (n+1), D i) := by
      rw [measureReal_biUnion_finset hd hm,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      obtain ⟨i,hi,hω⟩ := Set.mem_iUnion₂.mp hω
      exact hrescue i (Nat.le_of_lt_succ (mem_range.mp hi)) ⟨hω.1.1,hω.2⟩

#print axioms first_crossing_bound
end
end KiwiLean.P5d
