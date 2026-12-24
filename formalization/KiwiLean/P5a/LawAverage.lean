module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A finite law for the uniformly chosen child

A bounded array of integer counts gives a finite distribution by averaging
the point probabilities over the child index. Every positive atom is
attained, and the same distribution integrates every statistic of the count.
-/

@[expose] public section

namespace KiwiLean.P5a

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k N : ℕ}

private theorem law_coordinate (Y : Ω → ℕ → ℕ)
    (hm : ∀ i, Measurable (fun ω => Y ω i)) (hb : ∀ ω i, i < k → Y ω i ≤ N)
    (F : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    Integrable (fun ω => F (Y ω i)) μ ∧
    (∫ ω, F (Y ω i) ∂μ) =
      ∑ j : Fin (N+1), μ.real {ω | Y ω i = j.val} * F j.val := by
  let S (j : Fin (N+1)) := {ω | Y ω i = j.val}
  have hs (j) : MeasurableSet (S j) := measurableSet_eq_fun (hm i) measurable_const
  let g (j : Fin (N+1)) := (S j).indicator (fun _ : Ω => F j.val)
  have hg (j) : Integrable (g j) μ := (integrable_const _).indicator (hs j)
  have he (ω : Ω) : F (Y ω i) = ∑ j, g j ω := by
    let t : Fin (N+1) := ⟨Y ω i, Nat.lt_succ_of_le (hb ω i hi)⟩
    rw [sum_eq_single t]
    · exact (Set.indicator_of_mem (show ω ∈ S t from rfl) (fun _ : Ω => F t.val)).symm
    · exact fun j _ hj => Set.indicator_of_notMem (show ω ∉ S j from fun h => hj (Fin.ext h.symm)) _
    · exact fun h => (h (mem_univ t)).elim
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j)]
  exact sum_congr rfl fun j _ => (integral_indicator_const (F j.val) (hs j)).trans (smul_eq_mul ..)

/-- Integrability of the average of an arbitrary function of the bounded counts. -/
theorem integrable_law_average (Y : Ω → ℕ → ℕ)
    (hm : ∀ i, Measurable (fun ω => Y ω i)) (hb : ∀ ω i, i < k → Y ω i ≤ N)
    (F : ℕ → ℝ) :
    Integrable (fun ω => (∑ i ∈ range k, F (Y ω i)) / (k : ℝ)) μ :=
  (integrable_finsetSum (range k) (fun _ hi =>
    (law_coordinate (μ := μ) Y hm hb F (mem_range.mp hi)).1)).div_const _

/-- The probability law seen by a uniform index independent of the counts. -/
theorem law_average (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℕ → ℕ)
    (hm : ∀ i, Measurable (fun ω => Y ω i)) (hk : 0 < k)
    (hb : ∀ ω i, i < k → Y ω i ≤ N) :
    ∃ p : Fin (N+1) → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j, 0 < p j → ∃ ω i, i < k ∧ Y ω i = j.val) ∧
      (∀ F : ℕ → ℝ, (∑ j, p j * F j.val) =
        ∫ ω, (∑ i ∈ range k, F (Y ω i)) / (k : ℝ) ∂μ) := by
  let p (j : Fin (N+1)) := (∑ i ∈ range k, μ.real {ω | Y ω i = j.val}) / (k : ℝ)
  have he (F : ℕ → ℝ) : (∑ j, p j * F j.val) =
      ∫ ω, (∑ i ∈ range k, F (Y ω i)) / (k : ℝ) ∂μ := by
    have h (i) (hi : i ∈ range k) := law_coordinate (μ := μ) Y hm hb F (mem_range.mp hi)
    rw [integral_div, integral_finsetSum (range k) (fun i hi => (h i hi).1)]
    simp only [p, div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
    exact congrArg (· / (k : ℝ)) (sum_congr rfl fun i hi => (h i hi).2.symm)
  refine ⟨p, fun j => div_nonneg (sum_nonneg fun _ _ => measureReal_nonneg)
    (Nat.cast_nonneg _), ?_, ?_, he⟩
  · simpa [div_self (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)] using he (fun _ => 1)
  · intro j hj
    by_contra h
    have hzero (i) (hi : i ∈ range k) : μ.real {ω | Y ω i = j.val} = 0 := by
      have hs : {ω | Y ω i = j.val} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hw => h ⟨ω, i, mem_range.mp hi, hw⟩
      rw [hs, measureReal_empty]
    unfold p at hj
    rw [sum_eq_zero hzero, zero_div] at hj
    exact lt_irrefl _ hj

/-- Give every index an attained root count by assigning an arbitrary observed
count to the zero-weight indices. This lets deterministic bounds on the counts
apply to the entire index type of a local law. -/
theorem law_average_roots (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℕ → ℕ)
    (hm : ∀ i, Measurable (fun ω => Y ω i)) (hk : 0 < k)
    (hb : ∀ ω i, i < k → Y ω i ≤ N) :
    ∃ (p : Fin (N+1) → ℝ) (roots : Fin (N+1) → ℕ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      (∀ j, ∃ ω i, i < k ∧ Y ω i = roots j) ∧
      (∀ F : ℕ → ℝ, (∑ j, p j * F (roots j)) =
        ∫ ω, (∑ i ∈ range k, F (Y ω i)) / (k : ℝ) ∂μ) := by
  obtain ⟨p, hp, htotal, hs, he⟩ := law_average μ Y hm hk hb
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let roots (j : Fin (N+1)) := if 0 < p j then j.val else Y ω₀ 0
  refine ⟨p, roots, hp, htotal, ?_, ?_⟩
  · intro j
    unfold roots
    split
    · exact hs j ‹_›
    · exact ⟨ω₀, 0, hk, rfl⟩
  · intro F
    rw [← he F]
    refine sum_congr rfl fun j _ => ?_
    rcases (hp j).eq_or_lt with hz | hj
    · rw [← hz, zero_mul, zero_mul]
    · simp only [roots, ite_eq_left hj]

end KiwiLean.P5a
