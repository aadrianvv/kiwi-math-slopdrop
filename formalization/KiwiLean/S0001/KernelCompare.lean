import KiwiLean.S0001.KernelBlock
import KiwiLean.S0001.MeetingFinite

open scoped BigOperators Matrix Matrix.Norms.Operator Topology NNReal
open Matrix NormedSpace
namespace KiwiLean.S0001.KernelCompare
open UniformizedSemigroup PoissonBlock KernelBlock
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exponential semigroup of a stochastic or killed transition matrix. -/
def kernel (P : Matrix V V ℝ) (s : ℝ) : Matrix V V ℝ := NormedSpace.exp (s • (P - 1))

lemma kernel_add (P : Matrix V V ℝ) (s t : ℝ) : kernel P (s+t) = kernel P s * kernel P t := by
  unfold kernel
  rw [add_smul, Matrix.exp_add_of_commute _ _]
  exact ((Commute.refl (P - 1)).smul_left s).smul_right t

lemma matrix_pow_nonneg (P : Matrix V V ℝ) (hp : ∀ i j, 0 ≤ P i j) (n : ℕ) :
    ∀ i j, 0 ≤ (P^n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hp k j))

lemma matrix_pow_le (K P : Matrix V V ℝ) (hk : ∀ i j, 0 ≤ K i j)
    (hp : ∀ i j, K i j ≤ P i j) (n : ℕ) : ∀ i j, (K^n) i j ≤ (P^n) i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul (ih i k) (hp k j) (hk k j) (matrix_pow_nonneg P (fun i j => (hk i j).trans (hp i j)) n i k)

def entryEval (i j : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _A _B := rfl
  map_smul' _c _A := rfl

/-- The nonnegative matrix exponential expansion is monotone in the
nonnegative uniformization matrix. -/
theorem kernel_entry_le (K P : Matrix V V ℝ) (hk : ∀ i j, 0 ≤ K i j)
    (hp : ∀ i j, K i j ≤ P i j) (s : ℝ≥0) (i j : V) :
    kernel K s i j ≤ kernel P s i j := by
  let L : Matrix V V ℝ →L[ℝ] ℝ := (entryEval i j).toContinuousLinearMap
  have hK := L.hasSum (exp_poisson K (s : ℝ))
  have hP := L.hasSum (exp_poisson P (s : ℝ))
  have hle : ∀ n : ℕ, L ((Real.exp (-s) * s ^ n / n.factorial) • K ^ n) ≤
      L ((Real.exp (-s) * s ^ n / n.factorial) • P ^ n) := by
    intro n
    change (weight s n) * (K ^ n) i j ≤ (weight s n) * (P ^ n) i j
    exact mul_le_mul_of_nonneg_left (matrix_pow_le K P hk hp n i j) (weight_nonneg s n)
  have hsum := hK.summable.tsum_le_tsum hle hP.summable
  rw [hK.tsum_eq, hP.tsum_eq] at hsum
  exact hsum

theorem kernel_entry_nonneg (P : Matrix V V ℝ) (hp : ∀ i j, 0 ≤ P i j) (s : ℝ≥0) (i j : V) :
    0 ≤ kernel P s i j := by
  let L : Matrix V V ℝ →L[ℝ] ℝ := (entryEval i j).toContinuousLinearMap
  have hP := L.hasSum (exp_poisson P (s : ℝ))
  have hnon : ∀ n : ℕ, 0 ≤ L ((Real.exp (-s) * s ^ n / n.factorial) • P ^ n) := by
    intro n
    change 0 ≤ weight s n * (P ^ n) i j
    exact mul_nonneg (weight_nonneg s n) (matrix_pow_nonneg P hp n i j)
  have hsum : 0 ≤ ∑' n, L ((Real.exp (-s) * s ^ n / n.factorial) • P ^ n) := tsum_nonneg hnon
  rw [hP.tsum_eq] at hsum
  exact hsum

/-- Survival at a time s is in [0,1] for a killed stochastic kernel. -/
theorem survival_bounds (P : V → V → ℝ) (B : Finset V)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) (s : ℝ≥0) (x : V) :
    0 ≤ (kernel (killedMatrix P B) s *ᵥ SetSeries.alive B) x ∧
      (kernel (killedMatrix P B) s *ᵥ SetSeries.alive B) x ≤ 1 := by
  let f := SetSeries.alive B
  have hf : 0 ≤ f := by intro z; simp [f, SetSeries.alive]; split <;> norm_num
  have hK := SetSeries.step_mono P B hp
  have h0 (n : ℕ) : 0 ≤ HittingSeries.evolve (SetSeries.step P B) n f x := by
    have hb := HittingSeries.evolve_mono _ hK n hf
    rw [HittingSeries.evolve_zero] at hb
    exact hb x
  have hh := kernel_action_hasSum P B f s x
  have hp0 (n : ℕ) : 0 ≤ weight s n * HittingSeries.evolve (SetSeries.step P B) n f x :=
    mul_nonneg (weight_nonneg s n) (h0 n)
  have hsum : 0 ≤ ∑' n, weight s n * HittingSeries.evolve (SetSeries.step P B) n f x := tsum_nonneg hp0
  rw [hh.tsum_eq] at hsum
  refine ⟨hsum, ?_⟩
  have hle (n : ℕ) : weight s n * HittingSeries.evolve (SetSeries.step P B) n f x ≤ weight s n := by
    simpa using mul_le_mul_of_nonneg_left (evolve_alive_le_one P B hp hs n x) (weight_nonneg s n)
  have hsle := hh.summable.tsum_le_tsum hle (weight_hasSum s).summable
  rw [hh.tsum_eq, (weight_hasSum s).tsum_eq] at hsle
  exact hsle

/-- Survival at s+t is bounded by the unrestricted distribution at s,
followed by survival at t. This is the deterministic kernel comparison
needed for transferring stationary block success to arbitrary starts. -/
theorem survival_le_after_mixing (P : V → V → ℝ) (B : Finset V)
    (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) (s t : ℝ≥0) (x : V) :
    (kernel (killedMatrix P B) (s+t) *ᵥ SetSeries.alive B) x ≤
      ∑ z, kernel (Matrix.of P) s x z * (kernel (killedMatrix P B) t *ᵥ SetSeries.alive B) z := by
  rw [kernel_add, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro z _
  have hle := kernel_entry_le (killedMatrix P B) (Matrix.of P)
    (by intro i j; unfold killedMatrix; split <;> simp [hp])
    (by intro i j; unfold killedMatrix; split <;> simp [hp]) s x z
  exact mul_le_mul_of_nonneg_right hle (survival_bounds P B hp hs t z).1

end
end KiwiLean.S0001.KernelCompare

#print axioms KiwiLean.S0001.KernelCompare.survival_le_after_mixing
