import KiwiLean.S0001.MeetingFinite
import KiwiLean.S0001.HittingSeries
import KiwiLean.S0001.SetSeries
import KiwiLean.S0001.Uniformization
import KiwiLean.S0001.UniformizedSemigroup
import KiwiLean.S0001.PoissonBlock
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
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

def quasiStationary (x : Fin 2) : ℝ := if x = 0 then 1 else 0

theorem quasiStationary_tv {p : ℝ} (hp : 0 ≤ p) :
    totalVariation (quasiStationary) (stationary p) = p := by
  have h0 : quasiStationary 0 - stationary p 0 = p := by
    simp [quasiStationary, stationary]
  have h1 : quasiStationary 1 - stationary p 1 = -p := by
    simp [quasiStationary, stationary]
  rw [totalVariation, Fin.sum_univ_two, h0, h1, abs_of_nonneg hp,
    abs_of_nonpos (neg_nonpos.mpr hp)]
  ring

theorem uniform_eq_stationary (p : ℝ) (x z : Fin 2) :
    uniform p x z = stationary p z := by
  fin_cases z <;> simp [uniform_apply, stationary]

theorem uniform_mul_self (p : ℝ) :
    Matrix.of (uniform p) * Matrix.of (uniform p) = Matrix.of (uniform p) := by
  ext x z
  fin_cases z <;>
    simp [Matrix.mul_apply, uniform_eq_stationary, stationary, Fin.sum_univ_two] <;> ring

theorem uniform_pow_succ (p : ℝ) (n : ℕ) :
    (Matrix.of (uniform p)) ^ (n + 1) = Matrix.of (uniform p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, uniform_mul_self]

def entryEval {V : Type*} [Fintype V] [DecidableEq V] (x z : V) :
    Matrix V V ℝ →ₗ[ℝ] ℝ where
  toFun M := M x z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullTransition (p t : ℝ) (x z : Fin 2) : ℝ :=
  (kernel (Matrix.of (uniform p)) t) x z

theorem fullTransition_hasSum (p : ℝ) (t : ℝ≥0) (x z : Fin 2) :
    HasSum (fun n => PoissonBlock.weight t n * ((Matrix.of (uniform p)) ^ n) x z)
      (fullTransition p t x z) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := (entryEval x z).toContinuousLinearMap
  have h := L.hasSum (UniformizedSemigroup.exp_poisson (Matrix.of (uniform p)) (t : ℝ))
  convert h using 1
  · funext n
    rfl
  · rfl

theorem fullTransition_eq (p : ℝ) (t : ℝ≥0) (x z : Fin 2) :
    fullTransition p t x z = stationary p z + Real.exp (-(t : ℝ)) *
      ((if x = z then 1 else 0) - stationary p z) := by
  have htail := (hasSum_nat_add_iff' 1).mpr (fullTransition_hasSum p t x z)
  have hweight := (hasSum_nat_add_iff' 1).mpr (PoissonBlock.weight_hasSum t)
  have hweightπ := hweight.mul_right (stationary p z)
  simp only [Finset.sum_range_one, uniform_pow_succ, pow_zero, Matrix.one_apply,
    Matrix.of_apply, uniform_eq_stationary] at htail hweightπ
  have heq := htail.unique hweightπ
  norm_num [PoissonBlock.weight] at heq
  by_cases h : x = z <;> simp [h] at heq ⊢ <;> linear_combination heq

theorem fullTransition_eq_real {p t : ℝ} (ht : 0 ≤ t) (x z : Fin 2) :
    fullTransition p t x z = stationary p z + Real.exp (-t) *
      ((if x = z then 1 else 0) - stationary p z) := by
  let u : ℝ≥0 := ⟨t, ht⟩
  change fullTransition p (u : ℝ) x z = stationary p z + Real.exp (-(u : ℝ)) *
    ((if x = z then 1 else 0) - stationary p z)
  exact fullTransition_eq p u x z

def rowTV (p t : ℝ) (x : Fin 2) : ℝ :=
  totalVariation (fun z => fullTransition p t x z) (stationary p)

theorem rowTV_zero {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    rowTV p t 0 = p * Real.exp (-t) := by
  have h00 : fullTransition p t 0 0 - stationary p 0 = p * Real.exp (-t) := by
    rw [fullTransition_eq_real ht]
    simp [stationary]
    ring
  have h01 : fullTransition p t 0 1 - stationary p 1 = -(p * Real.exp (-t)) := by
    rw [fullTransition_eq_real ht]
    simp [stationary]
    ring
  rw [rowTV, totalVariation, Fin.sum_univ_two, h00, h01,
    abs_of_nonneg (mul_nonneg hp.le (Real.exp_pos _).le),
    abs_of_nonpos (neg_nonpos.mpr (mul_nonneg hp.le (Real.exp_pos _).le))]
  ring

theorem rowTV_one {p t : ℝ} (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    rowTV p t 1 = (1 - p) * Real.exp (-t) := by
  have h10 : fullTransition p t 1 0 - stationary p 0 = -((1 - p) * Real.exp (-t)) := by
    rw [fullTransition_eq_real ht]
    simp [stationary]
    ring
  have h11 : fullTransition p t 1 1 - stationary p 1 = (1 - p) * Real.exp (-t) := by
    rw [fullTransition_eq_real ht]
    simp [stationary]
    ring
  rw [rowTV, totalVariation, Fin.sum_univ_two, h10, h11,
    abs_of_nonpos (neg_nonpos.mpr (mul_nonneg (by linarith) (Real.exp_pos _).le)),
    abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  ring

def worstTV (p t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (rowTV p t)

theorem worstTV_eq {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (ht : 0 ≤ t) :
    worstTV p t = (1 - p) * Real.exp (-t) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    fin_cases x
    · change rowTV p t 0 ≤ _
      rw [rowTV_zero hp0 ht]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · change rowTV p t 1 ≤ _
      rw [rowTV_one (by linarith) ht]
  · have h := Finset.le_sup' (fun x => rowTV p t x) (Finset.mem_univ 1)
    rwa [rowTV_one (by linarith) ht] at h

theorem worstTV_le_iff {p t b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (ht : 0 ≤ t) :
    worstTV p t ≤ b ↔ Real.log ((1 - p) / b) ≤ t := by
  rw [worstTV_eq hp0 hp1 ht, Real.log_le_iff_le_exp (div_pos (by linarith) hb)]
  have he : 0 < Real.exp t := Real.exp_pos t
  constructor
  · intro h
    have h' : (1 - p) / Real.exp t ≤ b := by
      simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm] using h
    apply (div_le_iff₀ hb).mpr
    have h'' := (div_le_iff₀ he).mp h'
    nlinarith
  · intro h
    have h' := (div_le_iff₀ hb).mp h
    have h'' : (1 - p) / Real.exp t ≤ b := by
      apply (div_le_iff₀ he).mpr
      nlinarith
    simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm] using h''

noncomputable def mixingTime (p b : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ worstTV p t ≤ b}

theorem mixingTime_eq_log {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    mixingTime p b = Real.log ((1 - p) / b) := by
  let s : ℝ := Real.log ((1 - p) / b)
  have hs : 0 < s := by
    apply Real.log_pos
    exact (lt_div_iff₀ hb).mpr (by simpa using hba)
  have hmem : s ∈ {t : ℝ | 0 ≤ t ∧ worstTV p t ≤ b} := by
    exact ⟨hs.le, (worstTV_le_iff hp0 hp1 hb hs.le).mpr le_rfl⟩
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ worstTV p t ≤ b} := by
    refine ⟨0, ?_⟩
    intro t ht
    exact ht.1
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · apply le_csInf ⟨s, hmem⟩
    intro t ht
    exact (worstTV_le_iff hp0 hp1 hb ht.1).mp ht.2

theorem stationarySurvival_eq {p t : ℝ} (ht : 0 ≤ t) :
    stationarySurvival p t = (1 - p) * Real.exp (-(p * t)) := by
  rw [stationarySurvival, Fin.sum_univ_two]
  simp [stationary, survival_zero ht, survival_one ht]

theorem scaled_stationarySurvival {p t : ℝ} (ht : 0 ≤ t) :
    Real.exp (p * t) * stationarySurvival p t = 1 - p := by
  rw [stationarySurvival_eq ht]
  calc
    Real.exp (p * t) * ((1 - p) * Real.exp (-(p * t))) =
        (1 - p) * (Real.exp (p * t) * Real.exp (-(p * t))) := by ring
    _ = 1 - p := by rw [← Real.exp_add]; simp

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

def normalizedSurvival (p t : ℝ) : ℝ := (1 - p) * Real.exp (-(1 - p) * t)

theorem normalizedSurvival_eq {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    normalizedSurvival p t = stationarySurvival p (stationaryMean p * t) := by
  have hm : 0 ≤ stationaryMean p := by
    rw [stationaryMean_eq hp0]
    exact div_nonneg (by linarith) hp0.le
  rw [normalizedSurvival, stationarySurvival_eq (mul_nonneg hm ht), stationaryMean_eq hp0]
  congr 2
  field_simp [hp0.ne']

def normalizedW1 (p : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, |normalizedSurvival p t - Real.exp (-t)|

theorem normalizedSurvival_integrable {p : ℝ} (hp1 : p < 1) :
    IntegrableOn (normalizedSurvival p) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -(1 - p)) (by linarith) (0 : ℝ)).const_mul (1 - p)
  change IntegrableOn (fun t => (1 - p) * Real.exp (-(1 - p) * t)) (Ioi 0)
  exact h

theorem normalizedW1_integrable {p : ℝ} (hp1 : p < 1) :
    IntegrableOn (fun t => |normalizedSurvival p t - Real.exp (-t)|) (Ioi 0) := by
  apply Integrable.abs
  apply (normalizedSurvival_integrable hp1).sub
  simpa only [neg_one_mul] using
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ))

theorem normalizedSurvival_sub_exp_le {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (ht : t ∈ Icc 0 (1 / 4)) :
    normalizedSurvival p t - Real.exp (-t) ≤ -(p / 2) * Real.exp (-t) := by
  have ht0 : 0 ≤ t := ht.1
  have ht4 : t ≤ 1 / 4 := ht.2
  have hpt0 : 0 ≤ p * t := mul_nonneg hp0.le ht0
  have hpt2 : p * t < 2 := by nlinarith
  have hd : 0 < 2 - p * t := by linarith
  have hexp := Real.exp_le_two_add_div_two_sub hpt0 hpt2
  have hF : (1 - p) * Real.exp (p * t) - 1 ≤
      (1 - p) * (2 + p * t) / (2 - p * t) - 1 := by
    have hp1' : 0 ≤ 1 - p := by linarith
    simpa only [mul_div_assoc] using sub_le_sub_right (mul_le_mul_of_nonneg_left hexp hp1') 1
  have hbound : (1 - p) * (2 + p * t) / (2 - p * t) - 1 ≤ -(p / 2) := by
    rw [show (1 - p) * (2 + p * t) / (2 - p * t) - 1 =
      (p * (2 * t - 2 - p * t)) / (2 - p * t) by field_simp [hd.ne']; ring]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hp0.le ht0, mul_nonneg hp0.le (sub_nonneg.mpr ht4)]
  have hF' : (1 - p) * Real.exp (p * t) - 1 ≤ -(p / 2) := hF.trans hbound
  rw [normalizedSurvival]
  have hEq : (1 - p) * Real.exp (-(1 - p) * t) - Real.exp (-t) =
      Real.exp (-t) * ((1 - p) * Real.exp (p * t) - 1) := by
    rw [show -(1 - p) * t = -t + p * t by ring, Real.exp_add]
    ring
  rw [hEq]
  have h := mul_le_mul_of_nonneg_left hF' (Real.exp_pos (-t)).le
  nlinarith

theorem normalizedW1_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    p * Real.exp (-(1 / 4)) / 8 ≤ normalizedW1 p := by
  let c : ℝ := (p / 2) * Real.exp (-(1 / 4))
  have hpoint : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      c ≤ |normalizedSurvival p t - Real.exp (-t)| := by
    intro t ht
    have hD := normalizedSurvival_sub_exp_le hp0 hp1 ht
    have hnonpos : normalizedSurvival p t - Real.exp (-t) ≤ 0 := by
      have he := Real.exp_pos (-t)
      have hprod : 0 ≤ (p / 2) * Real.exp (-t) := mul_nonneg (by positivity) he.le
      linarith
    rw [abs_of_nonpos hnonpos]
    calc
      c ≤ (p / 2) * Real.exp (-t) := by
        dsimp [c]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith [ht.2])
      _ ≤ -(normalizedSurvival p t - Real.exp (-t)) := by linarith
  have hsubset : Ioc (0 : ℝ) (1 / 4) ⊆ Ioi 0 := by
    intro t ht
    exact ht.1
  have hInt := normalizedW1_integrable (p := p) (by linarith)
  have hsmallInt : IntegrableOn (fun t => |normalizedSurvival p t - Real.exp (-t)|)
      (Ioc 0 (1 / 4)) := hInt.mono_set hsubset
  have hconstInt : IntegrableOn (fun _ : ℝ => c) (Ioc 0 (1 / 4)) := by
    apply integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hcomp : (∫ _t : ℝ in Ioc 0 (1 / 4), c) ≤
      ∫ t : ℝ in Ioc 0 (1 / 4), |normalizedSurvival p t - Real.exp (-t)| := by
    apply setIntegral_mono_on hconstInt hsmallInt measurableSet_Ioc
    intro t ht
    exact hpoint t (Ioc_subset_Icc_self ht)
  have hfull : (∫ t : ℝ in Ioc 0 (1 / 4), |normalizedSurvival p t - Real.exp (-t)|) ≤
      normalizedW1 p := by
    rw [normalizedW1]
    exact setIntegral_mono_set hInt (Filter.Eventually.of_forall (fun t => abs_nonneg _))
      hsubset.eventuallySubset
  have hconst : (∫ _t : ℝ in Ioc 0 (1 / 4), c) = p * Real.exp (-(1 / 4)) / 8 := by
    simp [MeasureTheory.integral_const, c, smul_eq_mul]
    ring
  calc
    p * Real.exp (-(1 / 4)) / 8 = ∫ _t : ℝ in Ioc 0 (1 / 4), c := hconst.symm
    _ ≤ ∫ t : ℝ in Ioc 0 (1 / 4), |normalizedSurvival p t - Real.exp (-t)| := hcomp
    _ ≤ normalizedW1 p := hfull

theorem rate_mean_error {p : ℝ} (hp0 : 0 < p) :
    |p * stationaryMean p - 1| = p := by
  have h : p * stationaryMean p - 1 = -p := by
    rw [stationaryMean_eq hp0]
    field_simp [hp0.ne']
    ring
  rw [h, abs_neg, abs_of_nonneg hp0.le]

theorem amplitude_error {p : ℝ} (hp0 : 0 ≤ p) : |(1 - p) - 1| = p := by
  rw [show (1 - p) - 1 = -p by ring, abs_neg, abs_of_nonneg hp0]

noncomputable def mixingRatio (p b : ℝ) : ℝ := mixingTime p b / stationaryMean p

theorem mixingRatio_eq {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    mixingRatio p b = p * Real.log ((1 - p) / b) / (1 - p) := by
  rw [mixingRatio, mixingTime_eq_log hp0 hp1 hb hba, stationaryMean_eq hp0]
  field_simp [hp0.ne']

theorem mixingRatio_pos {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) : 0 < mixingRatio p b := by
  rw [mixingRatio_eq hp0 hp1 hb hba]
  have hlog : 0 < Real.log ((1 - p) / b) := by
    apply Real.log_pos
    exact (lt_div_iff₀ hb).mpr (by simpa using hba)
  exact div_pos (mul_pos hp0 hlog) (by linarith)

theorem mixingRatio_le_two {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    mixingRatio p b ≤ 2 * p * Real.log (1 / b) := by
  have hb1 : b < 1 := by linarith
  have hlog1 : 0 < Real.log (1 / b) := by
    apply Real.log_pos
    exact (lt_div_iff₀ hb).mpr (by simpa using hb1)
  have hlogle : Real.log ((1 - p) / b) ≤ Real.log (1 / b) := by
    apply Real.log_le_log (div_pos (by linarith) hb)
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  rw [mixingRatio_eq hp0 hp1 hb hba]
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - p)).mpr
  calc
    p * Real.log ((1 - p) / b) ≤ p * Real.log (1 / b) :=
      mul_le_mul_of_nonneg_left hlogle hp0.le
    _ = (2 * p * Real.log (1 / b)) * (1 / 2 : ℝ) := by ring
    _ ≤ (2 * p * Real.log (1 / b)) * (1 - p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

theorem error_div_mixingRatio_ge {p b E : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) (hE : E = p) :
    (1 / 2 : ℝ) / Real.log (1 / b) ≤ E / mixingRatio p b := by
  have hb1 : b < 1 := by linarith
  have hlog1 : 0 < Real.log (1 / b) := by
    apply Real.log_pos
    exact (lt_div_iff₀ hb).mpr (by simpa using hb1)
  rw [hE]
  apply (le_div_iff₀ (mixingRatio_pos hp0 hp1 hb hba)).mpr
  calc
    ((1 / 2 : ℝ) / Real.log (1 / b)) * mixingRatio p b ≤
        ((1 / 2 : ℝ) / Real.log (1 / b)) * (2 * p * Real.log (1 / b)) :=
      mul_le_mul_of_nonneg_left (mixingRatio_le_two hp0 hp1 hb hba) (by positivity)
    _ = p := by field_simp [hlog1.ne']

def timeZeroError (p : ℝ) : ℝ := |stationarySurvival p 0 - Real.exp (-(p * 0))|

theorem timeZeroError_eq {p : ℝ} (hp0 : 0 < p) : timeZeroError p = p := by
  have h : stationarySurvival p 0 - Real.exp (-(p * 0)) = -p := by
    rw [stationarySurvival_eq le_rfl]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  rw [timeZeroError, h, abs_neg, abs_of_nonneg hp0.le]

theorem twoState_sharpness_lower_bounds {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    (1 / 2 : ℝ) / Real.log (1 / b) ≤ |p * stationaryMean p - 1| / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤ |(1 - p) - 1| / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤
        totalVariation quasiStationary (stationary p) / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤ timeZeroError p / mixingRatio p b := by
  exact ⟨error_div_mixingRatio_ge hp0 hp1 hb hba (rate_mean_error hp0),
    error_div_mixingRatio_ge hp0 hp1 hb hba (amplitude_error hp0.le),
    error_div_mixingRatio_ge hp0 hp1 hb hba (quasiStationary_tv hp0.le),
    error_div_mixingRatio_ge hp0 hp1 hb hba (timeZeroError_eq hp0)⟩

theorem normalizedW1_div_mixingRatio_ge {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    (Real.exp (-(1 / 4)) / 16) / Real.log (1 / b) ≤ normalizedW1 p / mixingRatio p b := by
  have hb1 : b < 1 := by linarith
  have hlog1 : 0 < Real.log (1 / b) := by
    apply Real.log_pos
    exact (lt_div_iff₀ hb).mpr (by simpa using hb1)
  apply (le_div_iff₀ (mixingRatio_pos hp0 hp1 hb hba)).mpr
  calc
    ((Real.exp (-(1 / 4)) / 16) / Real.log (1 / b)) * mixingRatio p b ≤
        ((Real.exp (-(1 / 4)) / 16) / Real.log (1 / b)) * (2 * p * Real.log (1 / b)) :=
      mul_le_mul_of_nonneg_left (mixingRatio_le_two hp0 hp1 hb hba) (by positivity)
    _ = p * Real.exp (-(1 / 4)) / 8 := by field_simp [hlog1.ne']; ring
    _ ≤ normalizedW1 p := normalizedW1_lower hp0 hp1.le

theorem twoState_all_sharpness_lower_bounds {p b : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) :
    (1 / 2 : ℝ) / Real.log (1 / b) ≤ |p * stationaryMean p - 1| / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤ |(1 - p) - 1| / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤
        totalVariation quasiStationary (stationary p) / mixingRatio p b ∧
      (1 / 2 : ℝ) / Real.log (1 / b) ≤ timeZeroError p / mixingRatio p b ∧
      (Real.exp (-(1 / 4)) / 16) / Real.log (1 / b) ≤
        normalizedW1 p / mixingRatio p b := by
  exact ⟨error_div_mixingRatio_ge hp0 hp1 hb hba (rate_mean_error hp0),
    error_div_mixingRatio_ge hp0 hp1 hb hba (amplitude_error hp0.le),
    error_div_mixingRatio_ge hp0 hp1 hb hba (quasiStationary_tv hp0.le),
    error_div_mixingRatio_ge hp0 hp1 hb hba (timeZeroError_eq hp0),
    normalizedW1_div_mixingRatio_ge hp0 hp1 hb hba⟩

theorem weightedMean_eq {p : ℝ} (hp0 : 0 < p) :
    weightedMean p = (1 - p) / p := by
  rw [weightedMean, Fin.sum_univ_two]
  simp [stationary, meanFrom_zero hp0, meanFrom_one]
  field_simp [hp0.ne']

theorem twoState_sharpness_data {p b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hb : 0 < b) (hba : b < 1 - p) (ht : 0 ≤ t) :
    Real.exp (p * t) * stationarySurvival p t = 1 - p ∧
      worstTV p t = (1 - p) * Real.exp (-t) ∧
      mixingTime p b = Real.log ((1 - p) / b) ∧
      totalVariation (quasiStationary) (stationary p) = p ∧
      |p * stationaryMean p - 1| = p ∧ |(1 - p) - 1| = p ∧
      mixingRatio p b = p * Real.log ((1 - p) / b) / (1 - p) := by
  exact ⟨scaled_stationarySurvival ht, worstTV_eq hp0 hp1 ht,
    mixingTime_eq_log hp0 hp1 hb hba, quasiStationary_tv hp0.le,
    rate_mean_error hp0, amplitude_error hp0.le, mixingRatio_eq hp0 hp1 hb hba⟩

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
