import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite weighted second-moment inequality, with the mixed terms
expressed as pair probabilities for use with explicit two-time bounds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma weighted_events (s : Finset ℕ) {A : ℕ → Set Ω} (me : ∀ i, MeasurableSet (A i))
    {U : Set Ω} (mu : MeasurableSet U) (sub : ∀ i ∈ s, A i ⊆ U) (w : ℕ → ℝ) (B : ℝ) :
    2*B*(∑ i ∈ s, w i * μ.real (A i)) ≤
      (∑ i ∈ s, ∑ j ∈ s, w i*w j*μ.real (A i ∩ A j)) + B^2 * μ.real U := by
  let X i := (A i).indicator (fun _ => w i)
  let Y i j := (A i ∩ A j).indicator (fun _ => w i*w j)
  let Z := U.indicator (fun _ => B^2)
  have ix i : Integrable (X i) μ := (integrable_const _).indicator (me i)
  have iy i j : Integrable (Y i j) μ :=
    (integrable_const _).indicator ((me i).inter (me j))
  have iz : Integrable Z μ := (integrable_const _).indicator mu
  have iy' i : Integrable (fun x => ∑ j ∈ s, Y i j x) μ :=
    integrable_finsetSum _ (fun j _ => iy i j)
  have iy'' : Integrable (fun x => ∑ i ∈ s, ∑ j ∈ s, Y i j x) μ :=
    integrable_finsetSum _ (fun i _ => iy' i)
  have eq (i j) (x : Ω) : Y i j x = X i x*X j x := by
    simp only [X,Y,indicator,mem_inter_iff]
    by_cases a : x ∈ A i <;> by_cases b : x ∈ A j <;> simp [a,b]
  have H (x : Ω) : 2*B*(∑ i ∈ s, X i x) ≤ (∑ i ∈ s, ∑ j ∈ s, Y i j x) + Z x := by
    simp only [eq,←Finset.mul_sum,←Finset.sum_mul]
    by_cases q : x ∈ U
    · rw [show Z x = B^2 from indicator_of_mem q _]
      nlinarith [sq_nonneg ((∑ i ∈ s, X i x)-B)]
    have T : ∑ i ∈ s, X i x = 0 := Finset.sum_eq_zero
      (fun i hi => indicator_of_notMem (fun hx => q (sub i hi hx)) _)
    rw [T,show Z x = 0 from indicator_of_notMem q _]
    norm_num
  have J := integral_mono ((integrable_finsetSum _ (fun i _ => ix i)).const_mul (2*B))
    (iy''.add iz) H
  simp only [Pi.add_apply,integral_const_mul,integral_add iy'' iz,
    integral_finsetSum s (fun i _ => ix i),integral_finsetSum s (fun i _ => iy' i),
    integral_finsetSum s (fun j _ => iy _ j)] at J
  simpa only [X,Y,Z,integral_indicator_const _ (me _),
    integral_indicator_const _ ((me _).inter (me _)),integral_indicator_const _ mu,
    smul_eq_mul,mul_comm] using J

end KiwiLean.S0009
