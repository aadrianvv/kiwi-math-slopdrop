import KiwiLean.S0001.HittingSeries
import KiwiLean.S0001.SetSeries
import KiwiLean.S0001.Uniformization
import KiwiLean.S0001.UniformizedSemigroup
import KiwiLean.S0001.PoissonBlock
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Basic.NNReal.Defs

open scoped BigOperators Matrix Matrix.Norms.Operator Topology NNReal
open Matrix NormedSpace MeasureTheory Set KiwiLean.S0001
namespace KiwiLean.S0580
noncomputable section

def kernel {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (t • (P - 1))

def actionEval {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) (x : V) : Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := (M *ᵥ f) x
  map_add' _ _ := by simp [Matrix.add_mulVec]
  map_smul' _ _ := by simp [Matrix.smul_mulVec]

theorem kernel_action_hasSum {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → V → ℝ) (B : Finset V) (f : V → ℝ) (t : ℝ≥0) (x : V) :
    HasSum (fun n => PoissonBlock.weight t n *
      HittingSeries.evolve (SetSeries.step P B) n f x)
      ((kernel (UniformizedSemigroup.killedMatrix P B) t *ᵥ f) x) := by
  let L : Matrix V V ℝ →L[ℝ] ℝ := (actionEval f x).toContinuousLinearMap
  have h := L.hasSum (UniformizedSemigroup.exp_poisson
    (UniformizedSemigroup.killedMatrix P B) (t : ℝ))
  convert h using 1
  · funext n
    simp [PoissonBlock.weight, L, actionEval,
      UniformizedSemigroup.killedMatrix_pow_mulVec]
  · rfl

def rates (p : ℝ) (x z : Fin 2) : ℝ :=
  if x = 0 ∧ z = 1 then p else if x = 1 ∧ z = 0 then 1 - p else 0

def uniform (p : ℝ) (x z : Fin 2) : ℝ :=
  Uniformization.transition (rates p) (fun _ => 1) 1 x z

theorem uniform_apply (p : ℝ) (x z : Fin 2) :
    uniform p x z = if z = 0 then 1 - p else p := by
  fin_cases x <;> fin_cases z <;>
    norm_num [uniform, Uniformization.transition, rates, Fin.sum_univ_two]

theorem uniform_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ x z, 0 ≤ uniform p x z := by
  intro x z
  rw [uniform_apply]
  split <;> linarith

theorem uniform_row_sum (p : ℝ) (x : Fin 2) : ∑ z, uniform p x z = 1 := by
  rw [Fin.sum_univ_two]
  simp [uniform_apply]

theorem evolve_survival_one (p : ℝ) (n : ℕ) :
    HittingSeries.evolve (SetSeries.step (uniform p) {1}) n (SetSeries.alive {1}) 1 = 0 := by
  cases n <;> simp [HittingSeries.evolve, SetSeries.step_apply, SetSeries.alive]

theorem evolve_survival_zero (p : ℝ) (n : ℕ) :
    HittingSeries.evolve (SetSeries.step (uniform p) {1}) n (SetSeries.alive {1}) 0 =
      (1 - p) ^ n := by
  induction n with
  | zero => simp [HittingSeries.evolve, SetSeries.alive]
  | succ n ih =>
    rw [HittingSeries.evolve]
    simp [SetSeries.step_apply, uniform_apply, Fin.sum_univ_two, ih,
      evolve_survival_one, pow_succ]
    ring

def survival (p t : ℝ) (x : Fin 2) : ℝ :=
  (kernel (UniformizedSemigroup.killedMatrix (uniform p) {1}) t *ᵥ
    SetSeries.alive {1}) x

theorem survival_zero_hasSum (p : ℝ) (t : ℝ≥0) :
    HasSum (fun n => PoissonBlock.weight t n * (1 - p) ^ n) (survival p t 0) := by
  simpa only [survival, evolve_survival_zero] using
    (kernel_action_hasSum (uniform p) {1} (SetSeries.alive {1}) t 0)

theorem poisson_survival_hasSum (p : ℝ) (t : ℝ≥0) :
    HasSum (fun n => PoissonBlock.weight t n * (1 - p) ^ n)
      (Real.exp (-(p * (t : ℝ)))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp ((t : ℝ) * (1 - p))).mul_left
    (Real.exp (-(t : ℝ))) using 1
  · funext n
    simp only [PoissonBlock.weight, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

theorem survival_zero {p t : ℝ} (ht : 0 ≤ t) :
    survival p t 0 = Real.exp (-(p * t)) := by
  let u : ℝ≥0 := ⟨t, ht⟩
  exact (survival_zero_hasSum p u).unique (poisson_survival_hasSum p u)

theorem survival_one {p t : ℝ} (ht : 0 ≤ t) : survival p t 1 = 0 := by
  let u : ℝ≥0 := ⟨t, ht⟩
  apply HasSum.unique (kernel_action_hasSum (uniform p) {1}
    (SetSeries.alive {1}) u 1)
  simp [evolve_survival_one]

def stationary (p : ℝ) (x : Fin 2) : ℝ := if x = 1 then p else 1 - p

def stationarySurvival (p t : ℝ) : ℝ := ∑ x, stationary p x * survival p t x

theorem stationary_sum (p : ℝ) : ∑ x, stationary p x = 1 := by
  rw [Fin.sum_univ_two]
  simp [stationary]

theorem stationary_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ x, 0 ≤ stationary p x := by
  intro x
  fin_cases x <;> simp [stationary] <;> linarith

theorem stationary_uniform (p : ℝ) (z : Fin 2) :
    ∑ x, stationary p x * uniform p x z = stationary p z := by
  rw [Fin.sum_univ_two]
  fin_cases z <;> simp [stationary, uniform_apply] <;> ring

theorem stationarySurvival_eq {p t : ℝ} (ht : 0 ≤ t) :
    stationarySurvival p t = (1 - p) * Real.exp (-(p * t)) := by
  rw [stationarySurvival, Fin.sum_univ_two]
  simp [stationary, survival_zero ht, survival_one ht]

def meanFrom (p : ℝ) (x : Fin 2) : ℝ := ∫ t : ℝ in Ioi 0, survival p t x

theorem meanFrom_zero {p : ℝ} (hp0 : 0 < p) : meanFrom p 0 = 1 / p := by
  rw [meanFrom]
  calc
    (∫ t : ℝ in Ioi 0, survival p t 0) = ∫ t : ℝ in Ioi 0, Real.exp (-(p * t)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact survival_zero ht.le
    _ = 1 / p := by
      rw [show (fun t : ℝ => Real.exp (-(p * t))) = fun t => Real.exp ((-p) * t) by
        funext t; congr 1; ring]
      rw [integral_exp_mul_Ioi (a := -p) (by linarith) (0 : ℝ)]
      field_simp [hp0.ne']
      simp

theorem meanFrom_one (p : ℝ) : meanFrom p 1 = 0 := by
  rw [meanFrom]
  calc
    (∫ t : ℝ in Ioi 0, survival p t 1) = ∫ _t : ℝ in Ioi 0, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact survival_one ht.le
    _ = 0 := by simp

def stationaryMean (p : ℝ) : ℝ := ∫ t : ℝ in Ioi 0, stationarySurvival p t

def weightedMean (p : ℝ) : ℝ := ∑ x, stationary p x * meanFrom p x

theorem stationaryMean_eq {p : ℝ} (hp0 : 0 < p) :
    stationaryMean p = (1 - p) / p := by
  rw [stationaryMean]
  calc
    (∫ t : ℝ in Ioi 0, stationarySurvival p t) =
        ∫ t : ℝ in Ioi 0, (1 - p) * Real.exp (-(p * t)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact stationarySurvival_eq ht.le
    _ = (1 - p) / p := by
      rw [MeasureTheory.integral_const_mul]
      rw [show (fun t : ℝ => Real.exp (-(p * t))) = fun t => Real.exp ((-p) * t) by
        funext t; congr 1; ring]
      rw [integral_exp_mul_Ioi (a := -p) (by linarith) (0 : ℝ)]
      field_simp [hp0.ne']
      norm_num [Real.exp_zero]

theorem weightedMean_eq {p : ℝ} (hp0 : 0 < p) :
    weightedMean p = (1 - p) / p := by
  rw [weightedMean, Fin.sum_univ_two]
  simp [stationary, meanFrom_zero hp0, meanFrom_one]
  field_simp [hp0.ne']

theorem twoState_chain_and_hitting {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ x z, 0 ≤ uniform p x z) ∧ (∀ x, ∑ z, uniform p x z = 1) ∧
      (∀ x, 0 ≤ stationary p x) ∧ (∑ x, stationary p x = 1) ∧
      (∀ z, ∑ x, stationary p x * uniform p x z = stationary p z) ∧
      stationarySurvival p t = (1 - p) * Real.exp (-(p * t)) ∧
      stationaryMean p = (1 - p) / p ∧ weightedMean p = (1 - p) / p := by
  exact ⟨uniform_nonneg hp0.le hp1.le, uniform_row_sum p,
    stationary_nonneg hp0.le hp1.le, stationary_sum p, stationary_uniform p,
    stationarySurvival_eq ht, stationaryMean_eq hp0, weightedMean_eq hp0⟩

end
end KiwiLean.S0580
