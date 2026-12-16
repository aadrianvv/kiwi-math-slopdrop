module

public import KiwiLean.R192.MatrixBernoulliReweight
public import KiwiLean.R192.BernoulliCube

@[expose] public section

/-! # Expected mixed-discriminant replacement for a finite matrix cloud -/

namespace KiwiLean.R192.FiniteCloudReplacement

open Matrix MixedDiscriminantPositivity MixedDiscriminantNormalized MixedBernoulliStep
  BernoulliReplacement MatrixBernoulliReweight ResolventMonotonicity BernoulliCube
open scoped MatrixOrder BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def selected (V : ι → Slot n) (η : ι → Bool) : Slot n :=
  ∑ i, indicator (η i) • V i

omit [DecidableEq ι] in
theorem selected_mem_interval (V : ι → Slot n) (hV : ∀ i, 0 ≤ V i)
    (hsum : ∑ i, V i = 1) (η : ι → Bool) :
    0 ≤ selected V η ∧ selected V η ≤ 1 := by
  unfold selected
  constructor
  · apply Finset.sum_nonneg
    intro i _
    apply smul_nonneg _ (hV i)
    cases η i <;> simp [indicator]
  · rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    cases η i <;> simp [indicator, hV i]

theorem selected_toggle_mono (V : ι → Slot n) (hV : ∀ i, 0 ≤ V i) (i : ι)
    (o : {j // j ≠ i} → Bool) :
    selected V ((Equiv.funSplitAt i Bool).symm (false, o)) ≤
      selected V ((Equiv.funSplitAt i Bool).symm (true, o)) := by
  unfold selected
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = i
  · subst j
    simp [Equiv.funSplitAt, Equiv.piSplitAt, indicator, hV i]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]

theorem test_mixed_mono {k : Fin n} {W : Slot n} (hW : 0 ≤ W)
    {active : Finset (Fin n)} {r : Fin n → ℝ} (hr : ∀ j ∈ active, 0 < r j)
    {X Y : Slot n} (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : Y ≤ 1) :
    mixed (testSlots k W active r X) ≤ mixed (testSlots k W active r Y) := by
  have hpos (Z : Slot n) (hz : 0 ≤ Z) (hu : Z ≤ 1) (j : Fin n) :
      (testSlots k W active r Z j).PosSemidef := by
    by_cases h : j = k
    · simpa [testSlots, h] using hW.posSemidef
    by_cases hmem : j ∈ active
    · simpa [testSlots, h, hmem] using (reweight_mem_interval (hr j hmem) hz hu).1.posSemidef
    · simpa [testSlots, h, hmem] using (Matrix.PosDef.one : (1 : Slot n).PosDef).posSemidef
  apply mixed_monotone_slots _ _ (hpos X hx (hxy.trans hy)) (hpos Y (hx.trans hxy) hy)
  intro j
  by_cases h : j = k
  · simp [testSlots, h, Matrix.PosSemidef.zero]
  by_cases hmem : j ∈ active
  · simpa [testSlots, h, hmem] using Matrix.le_iff.mp (reweight_mono (hr j hmem) hx hxy hy)
  · simp [testSlots, h, hmem, Matrix.PosSemidef.zero]

theorem normalized_update_sum {γ : Type*} (s : Finset γ) (A : Fin n → Slot n)
    (k : Fin n) (U : γ → Slot n) :
    mixed (Function.update A k (∑ i ∈ s, U i)) =
      ∑ i ∈ s, mixed (Function.update A k (U i)) := by
  simp only [mixed, unnormalizedMixed_update_sum, Finset.sum_div]

theorem normalized_update_smul (A : Fin n → Slot n) (k : Fin n) (c : ℝ) (U : Slot n) :
    mixed (Function.update A k (c • U)) = c * mixed (Function.update A k U) := by
  simp only [mixed, MixedDiscriminantPermutation.unnormalizedMixed_update_smul, mul_div_assoc]

private theorem update_testSlots (k : Fin n) (W B : Slot n) (active : Finset (Fin n))
    (r : Fin n → ℝ) (X : Slot n) :
    Function.update (testSlots k W active r X) k B = testSlots k B active r X := by
  funext j
  by_cases h : j = k <;> simp [testSlots, h]

omit [DecidableEq ι] in
theorem mixed_selected_eq_sum (V : ι → Slot n) (η : ι → Bool)
    (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (X : Slot n) :
    mixed (testSlots k (selected V η) active r X) =
      ∑ i, indicator (η i) * mixed (testSlots k (V i) active r X) := by
  rw [← update_testSlots k 0, selected, normalized_update_sum]
  simp_rw [normalized_update_smul, update_testSlots]

omit [DecidableEq ι] in
theorem mixed_total_eq_sum (V : ι → Slot n) (hsum : ∑ i, V i = 1)
    (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (X : Slot n) :
    mixed (testSlots k 1 active r X) = ∑ i, mixed (testSlots k (V i) active r X) := by
  rw [← hsum]
  rw [← update_testSlots k 0, normalized_update_sum]
  simp_rw [update_testSlots]

theorem finite_cloud_replacement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (V : ι → Slot n) (hV : ∀ i, 0 ≤ V i) (hsum : ∑ i, V i = 1)
    (k : Fin n) (active : Finset (Fin n)) (r : Fin n → ℝ) (hr : ∀ j ∈ active, 0 < r j) :
    p * expectation p (fun η => mixed (testSlots k 1 active r (selected V η))) ≤
      expectation p (fun η => mixed (testSlots k (selected V η) active r (selected V η))) := by
  have hmono (i : ι) (o : {j // j ≠ i} → Bool) :
      mixed (testSlots k (V i) active r (selected V ((Equiv.funSplitAt i Bool).symm (false, o)))) ≤
      mixed (testSlots k (V i) active r (selected V ((Equiv.funSplitAt i Bool).symm (true, o)))) :=
    test_mixed_mono (hV i) hr (selected_mem_interval V hV hsum _).1
      (selected_toggle_mono V hV i o) (selected_mem_interval V hV hsum _).2
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    expectation_bit_replacement hp0 hp1 i
      (fun η => mixed (testSlots k (V i) active r (selected V η))) (hmono i))
  calc
    _ = ∑ i, p * expectation p (fun η => mixed (testSlots k (V i) active r (selected V η))) := by
      unfold expectation
      simp_rw [mixed_total_eq_sum V hsum, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ i, expectation p (fun η =>
        indicator (η i) * mixed (testSlots k (V i) active r (selected V η))) := h
    _ = _ := by
      unfold expectation
      simp_rw [mixed_selected_eq_sum, Finset.mul_sum]
      exact Finset.sum_comm

end
end KiwiLean.R192.FiniteCloudReplacement
