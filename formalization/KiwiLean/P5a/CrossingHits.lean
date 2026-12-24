import KiwiLean.P5a.Scale
import Mathlib.Analysis.Real.Sqrt

/-! The two-hit estimate for sampling a target during one crossing.
The hypotheses are stated in terms of actual events. No independence
is assumed between the trials, or between different crossings. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory Finset Real
noncomputable section

def lag (i j : ℕ) : ℝ := 1 / √(↑(j-i : ℕ) : ℝ)

theorem inv_sqrt_sum (T : ℕ) :
    (∑ j ∈ range T, 1 / √((j:ℝ)+1)) ≤ 2*√(T:ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h : 1 / √((T:ℝ)+1) ≤ 2 * (√((T:ℝ)+1) - √(T:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (√((T:ℝ)+1) - √(T:ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ (T:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg T)]
    linarith only [ih,h]

theorem lag_sum (T i : ℕ) : (∑ j ∈ range T, lag i j) ≤ 2*√(T:ℝ) := by
  induction T generalizing i with
  | zero => simp
  | succ T ih =>
    have h : 2*√(T:ℝ) ≤ 2*√(↑(T+1:ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast T.le_succ)) (by norm_num)
    refine le_trans ?_ h
    cases i with
    | zero =>
      rw [sum_range_succ']
      simpa only [lag,Nat.sub_zero,Nat.cast_zero,Real.sqrt_zero,div_zero,add_zero,
        Nat.cast_succ] using inv_sqrt_sum T
    | succ i =>
      rw [sum_range_succ']
      simpa only [lag,Nat.succ_sub_succ_eq_sub,Nat.zero_sub,Nat.cast_zero,Real.sqrt_zero,
        div_zero,add_zero] using ih i

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsFiniteMeasure ν]
  {E : ℕ → Set Ξ} {T : ℕ} {A : ℝ}

/-- The trial indices are offsets into a window of T consecutive
sampling opportunities, not global observation times. -/
def hits (E : ℕ → Set Ξ) (T : ℕ) (ω : Ξ) : ℝ :=
  ∑ r ∈ range T, (E r).indicator (fun _ ↦ (1:ℝ)) ω

theorem hits_first (he : ∀ i < T, MeasurableSet (E i)) :
    Integrable (hits E T) ν ∧
    (∫ ω, hits E T ω ∂ν) = ∑ i ∈ range T, ν.real (E i) := by
  have hi (i) (hi : i ∈ range T) :
      Integrable ((E i).indicator (fun _ ↦ (1:ℝ))) ν :=
    (integrable_const _).indicator (he i (mem_range.mp hi))
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold hits
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i hi' ↦ integral_indicator_one (he i (mem_range.mp hi'))

theorem hits_pair (he : ∀ i < T, MeasurableSet (E i)) :
    Integrable (fun ω ↦ hits E T ω ^ 2) ν ∧
    (∫ ω, hits E T ω ^ 2 ∂ν) =
      ∑ i ∈ range T, ∑ j ∈ range T, ν.real (E i ∩ E j) := by
  let W (i j : ℕ) := (E i ∩ E j).indicator (fun _ ↦ (1:ℝ))
  have hm (i) (hi : i ∈ range T) (j) (hj : j ∈ range T) :
      MeasurableSet (E i ∩ E j) := (he i (mem_range.mp hi)).inter (he j (mem_range.mp hj))
  have hw (i) (hi : i ∈ range T) (j) (hj : j ∈ range T) :
      Integrable (W i j) ν := (integrable_const _).indicator (hm i hi j hj)
  have heq : (fun ω ↦ hits E T ω ^ 2) =
      fun ω ↦ ∑ i ∈ range T, ∑ j ∈ range T, W i j ω := by
    funext ω
    rw [hits,sq,sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [W,hi,hj]
  have hi (i) (hi : i ∈ range T) : Integrable (fun ω ↦ ∑ j ∈ range T, W i j ω) ν :=
    integrable_finsetSum _ (hw i hi)
  rw [heq]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun i hi' ↦ ?_
  rw [integral_finsetSum _ (hw i hi')]
  exact sum_congr rfl fun j hj ↦ integral_indicator_one (hm i hi' j hj)

/-- The target-bin length is of order 1/√T, and the fresh increment
density after j−i steps is O(1/√(j−i)). Summing the resulting two-hit
bounds costs an absolute factor, not a logarithm. -/
theorem hits_second (he : ∀ i < T, MeasurableSet (E i)) (ht : 0 < T) (ha : 0 ≤ A)
    (hp : ∀ i j, i < j → j < T →
      ν.real (E i ∩ E j) ≤ A / √(T:ℝ) * ν.real (E i) * lag i j) :
    (∫ ω, hits E T ω ^ 2 ∂ν) ≤ (1+4*A) * ∑ i ∈ range T, ν.real (E i) := by
  let W (i j : ℕ) := A / √(T:ℝ) * ν.real (E i) * lag i j
  have hw (i j : ℕ) : 0 ≤ W i j :=
    mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (by unfold lag; positivity)
  have hrow (i : ℕ) : (∑ j ∈ range T, W i j) ≤ 2*A * ν.real (E i) := by
    unfold W
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (lag_sum T i)
      (mul_nonneg (by positivity) measureReal_nonneg)).trans_eq ?_
    field_simp
  have hsum : (∑ i ∈ range T, ∑ j ∈ range T, W i j) ≤
      2*A * ∑ i ∈ range T, ν.real (E i) := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ ↦ hrow i)
  have hdiag : (∑ i ∈ range T, ∑ j ∈ range T, if i = j then ν.real (E i) else 0) =
      ∑ i ∈ range T, ν.real (E i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    simp [hi]
  rw [(hits_pair he).2]
  calc
    _ ≤ ∑ i ∈ range T, ∑ j ∈ range T,
        ((if i = j then ν.real (E i) else 0) + W i j + W j i) := by
      refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [ite_eq_right hij.ne,zero_add]
        exact (hp i j hij (mem_range.mp hj)).trans (le_add_of_nonneg_right (hw j i))
      · subst j
        rw [ite_eq_left rfl,Set.inter_self]
        exact (le_add_of_nonneg_right (hw i i)).trans (le_add_of_nonneg_right (hw i i))
      · rw [ite_eq_right hij.ne',zero_add,Set.inter_comm]
        exact (hp j i hij (mem_range.mp hi)).trans (le_add_of_nonneg_left (hw i j))
    _ ≤ _ := by
      simp only [sum_add_distrib,hdiag]
      rw [sum_comm (f := fun i j ↦ W j i)]
      linarith only [hsum]

#print axioms hits_second
end
end KiwiLean.P5a.Crossing
