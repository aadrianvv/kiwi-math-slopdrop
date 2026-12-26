import KiwiLean.S0009.FarRestart
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A hit anywhere inside a dyadic time window forces many
nearby terminal times to register a hit at a slightly lower level.
Integrating the count avoids a choice of mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def BlockHit (N : ℕ) (x : ℝ) : Set Path :=
  {w | ∃ n : ℕ, N ≤ n ∧ n < 2*N ∧ w ∈ MaxHit n (x*√n)}

lemma blockHit_meas (N : ℕ) (x : ℝ) : MeasurableSet (BlockHit N x) := by
  simp only [BlockHit,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (maxHit_meas n _))

lemma later_threshold {n m : ℕ} {x : ℝ} (p : 2 ≤ x)
    (t : (m:ℝ) ≤ n + (n:ℝ)/x^2) :
    (x-1/x)*√m ≤ x*√n := by
  have xp : 0 < x := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans
  have B : (x-1/x)^2 * (1 + 1/x^2) ≤ x^2 := by
    field_simp
    nlinarith [show 1 ≤ x^4 from one_le_pow₀ (by linarith)]
  rw [show (n:ℝ)+(n:ℝ)/x^2 = (1+1/x^2)*n by ring,←mul_assoc]
  exact mul_le_mul_of_nonneg_right B (Nat.cast_nonneg _)

lemma later_hits {w : Path} {N : ℕ} {x : ℝ} (p : 2 ≤ x) (h : w ∈ BlockHit N x) :
    ∃ s : Finset ℕ, s ⊆ Finset.Ico N (3*N) ∧ (N:ℝ)/x^2 ≤ s.card ∧
      ∀ m ∈ s, w ∈ MaxHit m ((x-1/x)*√m) := by
  obtain ⟨n,l,r,i,hi,z,hz,hf⟩ := h
  let k := ⌊(N:ℝ)/x^2⌋₊
  have K : (k:ℝ) ≤ (N:ℝ)/x^2 := Nat.floor_le (by positivity)
  have kl : k ≤ N := by
    exact_mod_cast K.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)))
  refine ⟨Finset.Icc n (n+k),?_,?_,?_⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  · rw [Nat.card_Icc,show n + k + 1 - n = k + 1 by omega,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  intro m hm
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hm
  have T : (m:ℝ) ≤ n + (n:ℝ)/x^2 := by
    apply (show (m:ℝ) ≤ n + (k:ℝ) by exact_mod_cast b).trans
    exact add_le_add le_rfl (K.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast l) (sq_nonneg _)))
  exact ⟨i,hi.trans a,z,(later_threshold p T).trans hz,hf⟩

lemma blockHit_bound {μ : Measure Path} [IsFiniteMeasure μ] {x : ℝ} (p : 2 ≤ x) (N : ℕ) :
    (N:ℝ)/x^2*μ.real (BlockHit N x) ≤
      ∑ m ∈ Finset.Ico N (3*N), μ.real (MaxHit m ((x-1/x)*√m)) := by
  let A (m : ℕ) := MaxHit m ((x-1/x)*√m)
  let Y m := (A m).indicator (fun _ => (1:ℝ))
  have iy m : Integrable (Y m) μ := (integrable_const _).indicator (maxHit_meas m _)
  have nn (m : ℕ) (w : Path) : 0 ≤ Y m w := indicator_nonneg (fun _ _ => zero_le_one) _
  let B := BlockHit N x
  let X := B.indicator (fun _ => (N:ℝ)/x^2)
  have ix : Integrable X μ := (integrable_const _).indicator (blockHit_meas N x)
  let S := Finset.Ico N (3*N)
  have H (w : Path) : X w ≤ ∑ m ∈ S, Y m w := by
    by_cases q : w ∈ B
    · obtain ⟨s,t,b,d⟩ := later_hits p q
      rw [show X w = (N:ℝ)/x^2 from indicator_of_mem q _]
      apply le_trans b
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg t (fun m _ _ => nn m w))
      have E : ∑ m ∈ s, Y m w = ∑ _m ∈ s, (1:ℝ) :=
        Finset.sum_congr rfl fun m hm => indicator_of_mem (d m hm) _
      simp [E]
    rw [show X w = 0 from indicator_of_notMem q _]
    exact Finset.sum_nonneg fun m _ => nn m w
  have J := integral_mono ix (integrable_finsetSum S (fun m _ => iy m)) H
  rw [integral_finsetSum S (fun m _ => iy m)] at J
  simpa only [X,B,Y,A,S,integral_indicator_const _ (maxHit_meas _ _),
    integral_indicator_const _ (blockHit_meas _ _),smul_eq_mul,one_mul,mul_comm] using J

end KiwiLean.S0009
