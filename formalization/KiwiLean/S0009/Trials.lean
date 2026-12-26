import KiwiLean.S0009.FrequentPositive
import KiwiLean.S0009.TrialReserve

/-! The two-time form of the divergent criterion. A Gaussian
increment cost suffices up to a polynomial multiple of the level.
For later times it suffices to compare to the unconditioned price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Trials (μ : Measure Ω) (a : ℕ → ℝ) (A : ℕ → Set Ω) (D c K : ℝ) : Prop where
  level : Monotone a
  pos : ∀ i, 0 < a i
  meas : ∀ i, MeasurableSet (A i)
  dp : 0 < D
  cp : 0 < c
  kp : 0 < K
  diagonal : ∀ i, weight i (a i) ≤ K
  close : ∀ m n : ℕ, m < n → (n:ℝ) ≤ D*m*(a n)^4 →
    μ.real (A m ∩ A n) ≤ K*μ.real (A m)*exp (-(c*penalty m n (a n)))
  far : ∀ m n : ℕ, m < n → D*m*(a n)^4 < (n:ℝ) →
    μ.real (A m ∩ A n) ≤ K*μ.real (A m)*μ.real (A n)

namespace Trials
variable {a : ℕ → ℝ} {D c K : ℝ} {A : ℕ → Set Ω} (T : Trials μ a A D c K)
include T

lemma fee : 0 < budgetMax D c := by
  have := T.cp
  have := T.dp
  unfold budgetMax;positivity

lemma pair (i j : ℕ) (h : i ≤ j) :
    let w := fun n => weight n (a n)
    w i*w j*μ.real (A i ∩ A j) ≤ w i*μ.real (A i) *
      (K*(1+budgetMax D c) * (w j*μ.real (A j)) +
        (K*reserve D c a i j - K*reserve D c a i (j+1))) := by
  have k := T.kp
  have b := T.fee
  have f := weight_nonneg i (a i)
  have g := weight_nonneg j (a j)
  have Q := reserve_drop T.dp T.cp T.level T.pos i j
  have p := mul_nonneg k.le Q.1
  dsimp only
  rw [←mul_sub, mul_assoc,mul_assoc (weight i _)]
  apply mul_le_mul_of_nonneg_left _ f
  rcases h.eq_or_lt with h|h
  · subst j
    rw [inter_self]
    have R : weight i (a i) ≤ K*(reserve D c a i i - reserve D c a i (i+1)) :=
      (T.diagonal i).trans (le_mul_of_one_le_right k.le (reserve_diag T.dp T.cp a i))
    rw [mul_comm (weight i _)]
    exact mul_le_mul_of_nonneg_left
      (R.trans (le_add_of_nonneg_left (by positivity))) measureReal_nonneg
  rcases le_or_gt (j:ℝ) (D*i*(a j)^4) with r|r
  · apply (mul_le_mul_of_nonneg_left (T.close i j h r) g).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (show 0 ≤ K*(1+budgetMax D c)*(weight j (a j)*μ.real (A j)) by positivity))
      measureReal_nonneg)
    calc
      _ = μ.real (A i)*(K*(weight j (a j)*exp (-(c*penalty i j (a j))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Q.2 h r) k.le)
        measureReal_nonneg
  apply (mul_le_mul_of_nonneg_left (T.far i j h r) g).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p) measureReal_nonneg)
  calc
    _ = μ.real (A i)*(K*(weight j (a j)*μ.real (A j))) := by ring
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_right k.le (by linarith)

theorem infinitely_often [IsFiniteMeasure μ] (div : ¬ Summable (fun i => weight i (a i)*μ.real (A i))) :
    0 < μ {ω | ∃ᶠ i in atTop, ω ∈ A i} := by
  have k := T.kp
  have b := T.fee
  apply frequent_positive T.meas (show 0 < 1/(4*(K*(1+budgetMax D c))) by positivity)
  intro M
  apply interval_hits T.meas (fun i => weight_nonneg i (a i)) (by positivity)
    (G := fun i j => K*reserve D c a i j) _ _ _ T.pair div M
  · exact fun i j => mul_nonneg k.le (reserve_nonneg T.dp T.cp a i j)
  · exact fun i j => mul_le_mul_of_nonneg_left (reserve_high T.dp T.cp T.level T.pos i j) k.le
  exact fun i j => mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (reserve_drop T.dp T.cp T.level T.pos i j).1) k.le

end Trials
end KiwiLean.S0009
