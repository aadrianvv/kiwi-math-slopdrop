import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! An independence-free void-probability criterion for the grid
representatives. The row laws, even the starting point in each row,
may change arbitrarily. No moment-determinacy theorem is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset Filter MeasureTheory
open scoped Topology

def alternatingBinom (m n : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (-1:ℝ)^j * (n.choose j : ℝ)

theorem alternating_zero (m : ℕ) : alternatingBinom m 0 = 1 := by
  unfold alternatingBinom
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj),Nat.cast_zero,mul_zero]
  · simp

theorem alternating_succ (m n : ℕ) :
    alternatingBinom m (n+1) = (-1:ℝ)^m * (n.choose m : ℝ) := by
  unfold alternatingBinom
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=m))

theorem alternating_void_bounds (k n : ℕ) :
    alternatingBinom (2*k+1) n ≤ (if n=0 then (1:ℝ) else 0) ∧
    (if n=0 then (1:ℝ) else 0) ≤ alternatingBinom (2*k) n := by
  cases n with
  | zero => simp [alternating_zero]
  | succ n =>
    have e : (-1:ℝ)^(2*k)=1 := by rw [pow_mul];norm_num
    have o : (-1:ℝ)^(2*k+1) = -1 := by rw [pow_succ,e,one_mul]
    simp only [Nat.succ_ne_zero,ite_false,alternating_succ,e,o,one_mul,neg_one_mul]
    exact ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩

def binomMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (j : ℕ) : ℝ :=
  ∫ ω, ((N ω).choose j : ℝ) ∂μ

theorem genuine_bonferroni {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (N : Ω → ℕ) (meas : Measurable N)
    (int : ∀j,Integrable (fun ω => ((N ω).choose j : ℝ)) μ) (k : ℕ) :
    (∑j∈range (2*k+2),(-1:ℝ)^j * binomMoment μ N j) ≤ μ.real {ω | N ω = 0} ∧
    μ.real {ω | N ω = 0} ≤ ∑j∈range (2*k+1),(-1:ℝ)^j * binomMoment μ N j := by
  classical
  let A : Set Ω := {ω | N ω=0}
  have ma : MeasurableSet A := measurableSet_eq_fun meas measurable_const
  have mi : Integrable (A.indicator (fun _ : Ω => (1:ℝ))) μ := (integrable_const 1).indicator ma
  have mi' : ∫ ω, A.indicator (fun _ : Ω => (1:ℝ)) ω ∂μ = μ.real A := by
    simpa only [smul_eq_mul,mul_one] using (integral_indicator_const (μ:=μ) (1:ℝ) ma)
  have bd (ω : Ω) : alternatingBinom (2*k+1) (N ω) ≤ A.indicator (fun _ : Ω => (1:ℝ)) ω ∧
      A.indicator (fun _ : Ω => (1:ℝ)) ω ≤ alternatingBinom (2*k) (N ω) := by
    simpa only [Set.indicator_apply,A,Set.mem_ofPred_eq] using alternating_void_bounds k (N ω)
  have ia (j : ℕ) : Integrable (fun ω => alternatingBinom j (N ω)) μ :=
    integrable_finsetSum _ (fun i _ => (int i).const_mul ((-1:ℝ)^i))
  have ev (j : ℕ) : (∫ ω, alternatingBinom j (N ω) ∂μ) =
      ∑i∈range (j+1),(-1:ℝ)^i * binomMoment μ N i := by
    unfold alternatingBinom binomMoment
    rw [integral_finsetSum _ (fun i _ => (int i).const_mul ((-1:ℝ)^i))]
    simp only [integral_const_mul]
  have lo := integral_mono (ia _) mi (fun ω => (bd ω).1)
  have hi := integral_mono mi (ia _) (fun ω => (bd ω).2)
  rw [ev,mi'] at lo
  rw [ev,mi'] at hi
  exact ⟨lo,hi⟩

/-- Limits along an arbitrary filter; selecting an adverse starting point
separately at each radius is covered. -/
theorem poisson_void_of_binom_moments {ι : Type*} (F : Filter ι)
    (V : ι → ℝ) (M : ι → ℕ → ℝ) (intensity : ℝ)
    (mom : ∀ j, Tendsto (fun i => M i j) F (𝓝 (intensity^j / j.factorial)))
    (bounds : ∀ i k, (∑j∈range (2*k+2),(-1:ℝ)^j * M i j) ≤ V i ∧
       V i ≤ ∑j∈range (2*k+1),(-1:ℝ)^j * M i j) :
    Tendsto V F (𝓝 (Real.exp (-intensity))) := by
  let truncSum := fun n : ℕ => ∑j∈range n,(-1:ℝ)^j*(intensity^j / j.factorial)
  have e : Tendsto truncSum atTop (𝓝 (Real.exp (-intensity))) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (-intensity)).tendsto_sum_nat
    rw [←Real.exp_eq_exp_ℝ] at H
    simpa only [truncSum,neg_eq_neg_one_mul intensity,mul_pow,mul_div_assoc] using H
  have lo : Tendsto (fun k : ℕ => truncSum (2*k+2)) atTop (𝓝 (Real.exp (-intensity))) := by
    apply e.comp
    exact tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun k h => by omega⟩)
  have hi : Tendsto (fun k : ℕ => truncSum (2*k+1)) atTop (𝓝 (Real.exp (-intensity))) := by
    apply e.comp
    exact tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun k h => by omega⟩)
  have poly (m : ℕ) : Tendsto (fun i => ∑j∈range m,(-1:ℝ)^j*M i j) F (𝓝 (truncSum m)) :=
    tendsto_finsetSum _ (fun j _ => (mom j).const_mul _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := (lo.eventually_const_lt ha).exists
    filter_upwards [(poly (2*k+2)).eventually_const_lt hk] with i h
    exact h.trans_le (bounds i k).1
  · intro a ha
    obtain ⟨k,hk⟩ := (hi.eventually_lt_const ha).exists
    filter_upwards [(poly (2*k+1)).eventually_lt_const hk] with i h
    exact (bounds i k).2.trans_lt h

#print axioms genuine_bonferroni
#print axioms poisson_void_of_binom_moments
end KiwiLean.S0003
