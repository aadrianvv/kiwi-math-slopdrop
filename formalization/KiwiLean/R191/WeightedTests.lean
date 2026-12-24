import KiwiLean.R191.WetComparison

/-!
# R191 lower bounds: local tests with overlapping supports

A family of centered tests need not be orthogonal. If pair expectations
are bounded by the mass of the intersection of corresponding regions,
the quadratic energy of any nonnegatively weighted test is bounded
by the energy of the corresponding weighted coverage function.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset

namespace KiwiLean.R191

variable {ι Ω X : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X}

private theorem weighted_square (b : ι → ℝ) {H : ι → Ω → ℝ}
    (hH : ∀ i, MemLp (H i) 2 P) :
    (∫ z, (∑ i, b i * H i z)^2 ∂P) =
      ∑ i, ∑ j, b i * b j * ∫ z, H i z * H j z ∂P := by
  let f (i j : ι) (z : Ω) := b i * b j * (H i z * H j z)
  have hf (i j : ι) : Integrable (f i j) P :=
    ((hH i).integrable_mul (hH j)).const_mul _
  have he (z : Ω) : (∑ i, b i * H i z)^2 = ∑ i, ∑ j, f i j z := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  simp only [f,integral_const_mul]

/-- Comparison with the quadratic energy of a weighted cover. -/
theorem weighted_tests_sq_le [IsFiniteMeasure μ] {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    {C : ι → Set X} (hC : ∀ i, MeasurableSet (C i)) {H : ι → Ω → ℝ}
    (hH : ∀ i, MemLp (H i) 2 P) {a : ℝ}
    (hpair : ∀ i j, (∫ z, H i z * H j z ∂P) ≤ a * μ.real (C i ∩ C j)) :
    (∫ z, (∑ i, b i * H i z)^2 ∂P) ≤
      a * ∫ x, (∑ i, b i * (C i).indicator (1 : X → ℝ) x)^2 ∂μ := by
  let U (i : ι) := (C i).indicator (1 : X → ℝ)
  have hu (i : ι) : MemLp (U i) 2 μ := (memLp_const (1:ℝ)).indicator (hC i).nullMeasurableSet
  have he (i j : ι) : (∫ x, U i x * U j x ∂μ) = μ.real (C i ∩ C j) := by
    rw [← integral_indicator_one ((hC i).inter (hC j))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hi : x ∈ C i <;> by_cases hj : x ∈ C j <;> simp [U,hi,hj]
  rw [weighted_square b hH,weighted_square b hu,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [he]
  convert mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (hb i) (hb j)) using 1
  ring

/-- A one-sided local covariance gain aggregates by completing a square.
The parameter r is arbitrary, so later choices can optimize the estimate. -/
theorem weighted_tests_variance [IsProbabilityMeasure P] {F : Ω → ℝ}
    (hF : MemLp F 2 P) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    {H : ι → Ω → ℝ} (hH : ∀ i, MemLp (H i) 2 P) {δ U r : ℝ}
    (hgain : ∀ i, δ ≤ ∫ z, (F z - ∫ y, F y ∂P) * H i z ∂P)
    (henergy : (∫ z, (∑ i, b i * H i z)^2 ∂P) ≤ U) (hr : 0 ≤ r) :
    2 * r * ((∑ i, b i) * δ) - r^2 * U ≤ variance F P := by
  let f (z : Ω) := F z - ∫ y, F y ∂P
  let g (z : Ω) := ∑ i, b i * H i z
  have hf : MemLp f 2 P := hF.sub (memLp_const _)
  have hg : MemLp g 2 P := memLp_finsetSum _ (fun i _ => (hH i).const_mul (b i))
  have hl : (∑ i, b i) * δ ≤ ∫ z, f z * g z ∂P := by
    have he (z : Ω) : f z * g z = ∑ i, b i * (f z * H i z) := by
      unfold g
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    rw [sum_mul,integral_finsetSum _ (f := fun i z => b i * (f z * H i z))
      (fun i _ => (hf.integrable_mul (hH i)).const_mul (b i))]
    refine sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hgain i) (hb i)
  have hcomp (z : Ω) : 2 * r * (f z * g z) - r^2 * g z^2 ≤ f z^2 := by
    nlinarith [sq_nonneg (f z - r * g z)]
  have hi : Integrable (fun z => 2 * r * (f z * g z)) P :=
    (hf.integrable_mul hg).const_mul _
  have hj := hg.integrable_sq.const_mul (r^2)
  have hv := integral_mono (hi.sub hj) hf.integrable_sq hcomp
  simp only [Pi.sub_apply,integral_sub hi hj,integral_const_mul] at hv
  rw [variance_eq_integral hF.aemeasurable]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * r))
    (mul_le_mul_of_nonneg_left henergy (sq_nonneg r))).trans hv

end KiwiLean.R191
