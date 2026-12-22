import KiwiLean.S0001.KernelGrid
import KiwiLean.S0001.CutHeatSetup
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Matrix NormedSpace MeasureTheory Set
namespace KiwiLean.S0001.Grid
noncomputable section

/-- Each Poisson weight has integral one as a function of its intensity:
this is the gamma-integral normalization, including the n=0 case. -/
theorem poisson_weight_integral (n : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) * t^n / n.factorial) = 1 := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hi := (Real.Gamma_eq_integral hn).symm.trans (Real.Gamma_nat_eq_factorial n)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hi
  rw [MeasureTheory.integral_div, hi, div_self (by positivity : (n.factorial:ℝ) ≠ 0)]

lemma poisson_weight_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t^n / n.factorial) (Ioi 0) := by
  exact Integrable.of_integral_ne_zero (by rw [poisson_weight_integral]; norm_num)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The expected physical first-entrance time: the integral of the exact
continuous-time killed survival kernel is the sum of step survivals divided
by the uniformization rate. There is no sampled-time hitting approximation
in either side of this identity. -/
theorem tail_integral_eq_uniformized (P : V → V → ℝ) (B : Finset V) (x : V)
    (r h : ℝ) (hr : 0 < r) (hP : ∀ i j, 0 ≤ P i j)
    (hmean : HasSum (fun n => HittingSeries.evolve (SetSeries.step P B) n
      (SetSeries.alive B) x / r) h) :
    (∫ t : ℝ in Ioi 0,
      (KernelCompare.kernel (UniformizedSemigroup.killedMatrix P B) (r*t) *ᵥ SetSeries.alive B) x) = h := by
  let a := fun n => HittingSeries.evolve (SetSeries.step P B) n (SetSeries.alive B) x
  have ha (n : ℕ) : 0 ≤ a n := by
    have hz : (0 : V → ℝ) ≤ SetSeries.alive B := by
      intro i; simp [SetSeries.alive]; split <;> norm_num
    have he := HittingSeries.evolve_mono _ (SetSeries.step_mono P B hP) n hz x
    rwa [HittingSeries.evolve_zero] at he
  have hsum : HasSum a (r*h) := by
    have hmul := hmean.mul_left r
    convert hmul using 1
    funext n
    dsimp [a]
    field_simp [hr.ne']
  let S := fun u : ℝ => (KernelCompare.kernel (UniformizedSemigroup.killedMatrix P B) u *ᵥ SetSeries.alive B) x
  let F := fun (n : ℕ) (u : ℝ) => (Real.exp (-u) * u^n / n.factorial) * a n
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    (poisson_weight_integrable n).mul_const (a n)
  have he (n : ℕ) : (∫ u in Ioi 0, F n u) = a n := by
    change (∫ u : ℝ in Ioi 0, (Real.exp (-u) * u^n / n.factorial) * a n) = _
    rw [MeasureTheory.integral_mul_const, poisson_weight_integral, one_mul]
  have heabs (n : ℕ) : (∫ u in Ioi 0, ‖F n u‖) = a n := by
    apply Eq.trans _ (he n)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    change 0 < u at hu
    have hnu : 0 ≤ F n u := by dsimp [F]; positivity [ha n]
    exact Real.norm_of_nonneg hnu
  have habs : Summable (fun n => ∫ u in Ioi 0, ‖F n u‖) := by
    simpa only [heabs] using hsum.summable
  have hs : (∫ u in Ioi 0, ∑' n, F n u) = r*h := by
    rw [← integral_tsum_of_summable_integral_norm hi habs]
    simpa only [he] using hsum.tsum_eq
  have hPoisson : (∫ u in Ioi 0, S u) = r*h := by
    apply Eq.trans _ hs
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    change 0 < u at hu
    exact (KernelBlock.kernel_action_hasSum P B (SetSeries.alive B) ⟨u,hu.le⟩ x).tsum_eq.symm
  change (∫ t in Ioi 0, S (r*t)) = h
  rw [integral_comp_mul_left_Ioi S 0 hr, mul_zero, hPoisson, smul_eq_mul]
  field_simp [hr.ne']

/-- The survival integral above is an actual convergent integral, including
the case of a zero starting distance (then survival vanishes identically). -/
theorem integrable_killed_survival (P : V → V → ℝ) (B : Finset V) (x : V)
    (r h : ℝ) (hr : 0 < r) (hP : ∀ i j, 0 ≤ P i j)
    (hmean : HasSum (fun n => HittingSeries.evolve (SetSeries.step P B) n
      (SetSeries.alive B) x / r) h) :
    IntegrableOn (fun t : ℝ =>
      (KernelCompare.kernel (UniformizedSemigroup.killedMatrix P B) (r*t) *ᵥ SetSeries.alive B) x) (Ioi 0) := by
  by_cases hx : x ∈ B
  · apply (integrable_zero ℝ ℝ (volume.restrict (Ioi 0))).congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (KernelGrid.survival_target_zero P B ⟨r*t,mul_nonneg hr.le (le_of_lt ht)⟩ x hx).symm
  · have hnon (n : ℕ) : 0 ≤ HittingSeries.evolve (SetSeries.step P B) n (SetSeries.alive B) x / r := by
      apply div_nonneg _ hr.le
      have ha : (0 : V → ℝ) ≤ SetSeries.alive B := by
        intro i; simp [SetSeries.alive]; split <;> norm_num
      have he := HittingSeries.evolve_mono _ (SetSeries.step_mono P B hP) n ha x
      rwa [HittingSeries.evolve_zero] at he
    have hstart : 0 < HittingSeries.evolve (SetSeries.step P B) 0 (SetSeries.alive B) x / r :=
      div_pos (by simp [HittingSeries.evolve,SetSeries.alive,hx]) hr
    have hh := hmean.summable.tsum_pos hnon 0 hstart
    rw [hmean.tsum_eq] at hh
    apply Integrable.of_integral_ne_zero
    rw [tail_integral_eq_uniformized P B x r h hr hP hmean]
    exact hh.ne'

private lemma singleton_step (P : V → V → ℝ) (y : V) :
    SetSeries.step P {y} = HittingSeries.step P y := by
  ext f x
  simp [SetSeries.step_apply, HittingSeries.step_apply]

omit [Fintype V] in
private lemma singleton_alive (y : V) :
    SetSeries.alive {y} = HittingSeries.alive y := by
  ext x
  simp [SetSeries.alive, HittingSeries.alive]

/-- The actual expected single-chain hitting time from the signed-generator
construction, now written as the continuous-time survival integral. -/
theorem setup_hitting_tail_integral {Q : V → V → ℝ} (S : Cut.AldousSetup Q) (y x : V) :
    (∫ t : ℝ in Ioi 0, (KernelCompare.kernel (UniformizedSemigroup.killedMatrix
      (Uniformization.transition S.a S.w S.r) {y}) (S.r*t) *ᵥ SetSeries.alive {y}) x) =
      S.h y x := by
  apply tail_integral_eq_uniformized _ _ _ _ _ S.r_pos
    (Uniformization.transition_nonnegative S.a S.w S.r S.a_nonneg S.w_pos S.r_pos S.r_cap)
  simpa only [singleton_step, singleton_alive] using S.actual_hitting_series y x

/-- The matching identity for first meeting of independent copies, using the
diagonal as target of the actual product chain. -/
theorem setup_meeting_tail_integral {Q : V → V → ℝ} (S : Cut.AldousSetup Q) (x : V × V) :
    (∫ t : ℝ in Ioi 0, (KernelCompare.kernel (UniformizedSemigroup.killedMatrix
      (Cut.pairUniform S.w S.a S.r) PairHitting.diagonal) (S.r*t) *ᵥ SetSeries.alive PairHitting.diagonal) x) =
      S.m x := by
  apply tail_integral_eq_uniformized _ _ _ _ _ S.r_pos
  · exact (Cut.pairUniform_stochastic S.w S.a S.w_pos S.a_nonneg S.a_balanced S.r S.r_pos S.r_pair_cap).1
  · exact S.actual_meeting_series x

end
end KiwiLean.S0001.Grid

#print axioms KiwiLean.S0001.Grid.tail_integral_eq_uniformized
#print axioms KiwiLean.S0001.Grid.setup_hitting_tail_integral
#print axioms KiwiLean.S0001.Grid.setup_meeting_tail_integral
