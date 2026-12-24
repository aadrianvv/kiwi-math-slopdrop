import KiwiLean.R404.GateJointEstimate

/-! A second-moment estimate for a finite collection of events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory
open scoped Classical

theorem union_moment {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A : Finset α) (E : α → Set Ω) (meas : ∀ i, MeasurableSet (E i))
    (M : ℝ) :
    2*M * (∑ i ∈ A, μ.real (E i)) ≤
      (∑ i ∈ A, ∑ j ∈ A, μ.real (E i ∩ E j)) +
      M^2 * μ.real (⋃ i ∈ A, E i) := by
  let U := ⋃ i ∈ A, E i
  have mu : MeasurableSet U := A.measurableSet_biUnion (fun i _ => meas i)
  let bit (S : Set Ω) := S.indicator (fun _ => (1:ℝ))
  have bi (S : Set Ω) (m : MeasurableSet S) : Integrable (bit S) μ :=
    (integrable_const _).indicator m
  have ix (i : α) (_ : i ∈ A) := bi (E i) (meas i)
  have ij (i : α) (j : α) (_ : j ∈ A) := bi (E i ∩ E j) ((meas i).inter (meas j))
  have row (i : α) (_ : i ∈ A) := integrable_finsetSum A (ij i)
  have cost := (integrable_finsetSum A ix).const_mul (2*M)
  have pay := (integrable_finsetSum A row).add ((bi U mu).const_mul (M^2))
  have bound : ∀ ω : Ω, 2*M * (∑ i ∈ A, bit (E i) ω) ≤
      (∑ i ∈ A, ∑ j ∈ A, bit (E i ∩ E j) ω) + M^2 * bit U ω := by
    intro ω
    have eq (i j : α) : bit (E i ∩ E j) ω = bit (E i) ω * bit (E j) ω := by
      by_cases a : ω ∈ E i <;> by_cases b : ω ∈ E j <;> simp [bit,a,b]
    simp_rw [eq,← Finset.mul_sum,← Finset.sum_mul]
    by_cases h : ω ∈ U
    · rw [show bit U ω = 1 from indicator_of_mem h _]
      nlinarith only [sq_nonneg ((∑ i ∈ A, bit (E i) ω) - M)]
    have zero : ∑ i ∈ A, bit (E i) ω = 0 := Finset.sum_eq_zero fun i hi =>
      indicator_of_notMem (fun g => h (mem_iUnion₂.mpr ⟨i,hi,g⟩)) _
    rw [zero,show bit U ω = 0 from indicator_of_notMem h _]
    simp
  have H := integral_mono cost pay bound
  simp only [Pi.add_apply] at H
  rw [integral_const_mul,integral_add (integrable_finsetSum A row)
    ((bi U mu).const_mul (M^2)),integral_const_mul,integral_finsetSum A ix,
    integral_finsetSum A row] at H
  have int (S : Set Ω) (m : MeasurableSet S) : (∫ x, bit S x ∂μ) = μ.real S := integral_indicator_one m
  rw [int U mu,show (∑ i ∈ A, ∫ x, bit (E i) x ∂μ) = ∑ i ∈ A, μ.real (E i) from
    Finset.sum_congr rfl fun i _ => int _ (meas i)] at H
  refine H.trans_eq (congrArg (· + M^2 * μ.real U) (Finset.sum_congr rfl ?_))
  intro i _
  rw [integral_finsetSum A (ij i)]
  exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((meas i).inter (meas j))

#print axioms union_moment
end KiwiLean.R404.Triangular.Nolin.Gates
