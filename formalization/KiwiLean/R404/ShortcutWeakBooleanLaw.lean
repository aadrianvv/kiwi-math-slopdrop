import KiwiLean.R404.ShortcutClosedStateTails

/-! R404: all finite Boolean combinations of the actual tests converge
from weak encoded-state laws once deterministic lower and upper
comparisons are calibrated in measure. One use of closed tails handles
the full combination; marginal convergence is not multiplied. -/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Classical BigOperators

namespace KiwiLean.R404

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] [PseudoMetricSpace S]

/-- Calibration of one event. The lower comparison is exact along every
convergent sequence. For the upper comparison, both the exceptional
discrete records and the enlargement of the limit event have arbitrarily
small independent error bounds. -/
structure WeaklyCalibratedBit (μ : ℕ → Measure X) (ν : Measure S) (F : ℕ → X → S)
    (E : ℕ → Set X) (L : Set S) : Prop where
  discrete_measurable : ∀ n, MeasurableSet (E n)
  limit_measurable : MeasurableSet L
  lower : ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : S), Tendsto k atTop atTop →
    Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y) → y ∈ L → ∀ᶠ n in atTop, x n ∈ E (k n)
  upper : ∀ ε > (0 : ℝ), ∃ (Lplus : Set S) (bad : ℕ → Set X), L ⊆ Lplus ∧
    ν.real (Lplus \ L) ≤ ε ∧ (∀ᶠ n in atTop, (μ n).real (bad n) ≤ ε) ∧
    ∀ (k : ℕ → ℕ) (x : ℕ → X) (y : S), Tendsto k atTop atTop →
      Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y) → y ∉ Lplus →
      ∀ᶠ n in atTop, x n ∈ E (k n) → x n ∈ bad (k n)

private theorem eventually_measureReal_lt_of_weaklyCalibratedBits
    [OpensMeasurableSpace S] {ι : Type*} [Fintype ι]
    (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S} (hν : Tendsto νn atTop (𝓝 ν))
    (F : ℕ → X → S) (hLaw : ∀ n, MeasurePreserving (F n) (μ n) (νn n : Measure S))
    (E : ι → ℕ → Set X) (L : ι → Set S)
    (h : ∀ i, WeaklyCalibratedBit μ (ν : Measure S) F (E i) (L i))
    (A : ℕ → Set X) (B : Set S)
    (test : ∀ n x y, (∀ i, x ∈ E i n ↔ y ∈ L i) → (x ∈ A n ↔ y ∈ B))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ n).real (A n) < (ν : Measure S).real B + ε := by
  let d := (ε/4) / ((Fintype.card ι : ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsum : (∑ _ : ι, d) ≤ ε/4 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have H : ((Fintype.card ι : ℝ)+1) * d = ε/4 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← H]
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  choose Lplus Bad hIncl hGap hBad hUpper using (fun i => (h i).upper d hd)
  let V := ⋃ i, Lplus i \ L i
  let bad (n : ℕ) := ⋃ i, Bad i n
  let Good (n : ℕ) := A n \ bad n
  have hV : (ν : Measure S).real V ≤ ε/4 :=
    (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => hGap i)).trans hsum)
  have hBad' : ∀ᶠ n in atTop, (μ n).real (bad n) ≤ ε/4 := by
    filter_upwards [eventually_all.mpr hBad] with n hn
    exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => hn i)).trans hsum)
  have hSeq (k : ℕ → ℕ) (x : ℕ → X) (y : S) (hk : Tendsto k atTop atTop)
      (hx : Tendsto (fun n => F (k n) (x n)) atTop (𝓝 y))
      (hGood : ∀ n, x n ∈ Good (k n)) : y ∈ B ∪ V := by
    by_cases hV' : y ∈ V
    · exact Or.inr hV'
    · have hAgree (i : ι) : ∀ᶠ n in atTop, (x n ∈ E i (k n) ↔ y ∈ L i) := by
        by_cases hy : y ∈ L i
        · exact ((h i).lower k x y hk hx hy).mono (fun _ hn => iff_of_true hn hy)
        · have hy' : y ∉ Lplus i := fun hi => hV' (mem_iUnion.mpr ⟨i, hi, hy⟩)
          exact (hUpper i k x y hk hx hy').mono fun n hn =>
            iff_of_false (fun he => (hGood n).2 (mem_iUnion.mpr ⟨i, hn he⟩)) hy
      obtain ⟨n, hn⟩ := (eventually_all.mpr hAgree).exists
      exact Or.inl ((test (k n) (x n) y hn).mp (hGood n).1)
  have hPort := eventually_measureReal_lt_of_closedStateTail μ hν F hLaw Good (B ∪ V) hSeq
    (show 0 < ε/4 by positivity)
  filter_upwards [hPort, hBad'] with n hn hnB
  have hU : (μ n).real (A n) ≤ (μ n).real (Good n) + (μ n).real (bad n) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases hb : x ∈ bad n
    · exact Or.inr hb
    · exact Or.inl ⟨hx, hb⟩
  have hVB := measureReal_union_le (μ := (ν : Measure S)) B V
  linarith only [hU, hVB, hV, hn, hnB, hε]

/-- Any event determined by a finite truth vector has the corresponding
limit probability, even with complemented tests and dependence among
the tests. No joint coupling is a premise or used in the proof. -/
theorem tendsto_measureReal_of_weaklyCalibratedBits
    [OpensMeasurableSpace S] {ι : Type*} [Fintype ι]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    {νn : ℕ → ProbabilityMeasure S} {ν : ProbabilityMeasure S} (hν : Tendsto νn atTop (𝓝 ν))
    (F : ℕ → X → S) (hLaw : ∀ n, MeasurePreserving (F n) (μ n) (νn n : Measure S))
    (E : ι → ℕ → Set X) (L : ι → Set S)
    (h : ∀ i, WeaklyCalibratedBit μ (ν : Measure S) F (E i) (L i))
    (A : ℕ → Set X) (B : Set S)
    (hA : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (test : ∀ n x y, (∀ i, x ∈ E i n ↔ y ∈ L i) → (x ∈ A n ↔ y ∈ B)) :
    Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 ((ν : Measure S).real B)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hHigh := eventually_measureReal_lt_of_weaklyCalibratedBits μ hν F hLaw E L h A B test hε
  have hLow := eventually_measureReal_lt_of_weaklyCalibratedBits μ hν F hLaw E L h
    (fun n => (A n)ᶜ) Bᶜ (fun n x y ht => not_congr (test n x y ht)) hε
  filter_upwards [hHigh, hLow] with n hn hn'
  rw [measureReal_compl (hA n), measureReal_compl hB, probReal_univ, probReal_univ] at hn'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hn, hn']

#print axioms tendsto_measureReal_of_weaklyCalibratedBits

end KiwiLean.R404
