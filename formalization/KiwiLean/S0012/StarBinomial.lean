import KiwiLean.S0012.IndependentSquare
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The eligible-child failure budget at a real fresh star. Chebyshev is
enough, since the expected number of eligible children grows exponentially
in the square of the current rank. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def starChildren {Ω : Type*} (E : Set Ω) (k : ℕ) (X : ℕ→Ω) : Finset ℕ :=
  (Finset.range k).filter fun i=>X i∈E

theorem starChildren_eq_sample {Ω : Type*} (E : Set Ω) (k : ℕ) (X : ℕ→Ω) :
    ((starChildren E k X).card:ℝ) = sampleSum (Finset.range k) (E.indicator (fun _=>(1:ℝ))) X := by
  unfold starChildren sampleSum
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro i _
  by_cases h : X i∈E <;> simp [h]

theorem measurable_starChildren {Ω : Type*} [MeasurableSpace Ω] {E : Set Ω} (hE : MeasurableSet E) (k : ℕ) :
    Measurable (starChildren E k) := by
  apply measurable_finset_iff.mpr;intro i
  apply measurableSet_setOfPred.mp
  by_cases hi : i<k
  · simp only [starChildren,Finset.mem_filter,Finset.mem_range,hi,true_and]
    exact ((measurable_pi_apply i) hE).congr (by ext X;rfl)
  · simp [starChildren,hi]

theorem star_failure_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) (k J : ℕ) (hp : 0<(k:ℝ)*μ.real E)
    (hJ : (J:ℝ)≤(k:ℝ)*μ.real E/2) :
    Measure.infinitePi (fun _ : ℕ=>μ) {X | (starChildren E k X).card<J} ≤ ENNReal.ofReal (4/((k:ℝ)*μ.real E)) := by
  let g := E.indicator (fun _ => (1:ℝ))
  have hm : Measurable g := measurable_const.indicator hE
  have hL : MemLp g 2 μ := (memLp_const (1:ℝ)).indicator hE.nullMeasurableSet
  have hmean : ∫ x,g x ∂μ = μ.real E := integral_indicator_one hE
  have hsq (x : Ω) : g x^2=g x := by by_cases h : x∈E <;> simp [g,h]
  have hv : variance g μ≤μ.real E := by
    apply (variance_le_expectation_sq hL.aestronglyMeasurable).trans_eq
    change (∫ x,g x^2 ∂μ)=μ.real E
    simp_rw [hsq];exact hmean
  have hb := sampleSum_lower_tail μ (Finset.range k) hm hL hmean hv (by simpa using hp)
  simp only [Finset.card_range] at hb
  apply (measure_mono ?_).trans hb
  intro X hx
  change sampleSum (Finset.range k) g X < _
  rw [←starChildren_eq_sample]
  exact (by exact_mod_cast hx : ((starChildren E k X).card:ℝ)<J).trans_le hJ

#print axioms star_failure_budget
end
end KiwiLean.S0012
