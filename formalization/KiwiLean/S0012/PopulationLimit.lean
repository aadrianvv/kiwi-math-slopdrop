import KiwiLean.S0012.Generation
import KiwiLean.S0012.GaltonWatson
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The population martingale normalization and its true descendant limit.
The limit is defined as an everywhere Borel telescoping series; on its
probability-one convergence event it is literally lim Z_n/m^n. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def population (m : ℝ) (n : ℕ) (T : Tree) : ℝ := (generation T n:ℝ) / m^n

def increment (m : ℝ) (n : ℕ) (T : Tree) := population m (n+1) T - population m n T

def popLimit (m : ℝ) (T : Tree) : ℝ := 1 + ∑' n : ℕ, increment m n T

@[simp] theorem population_zero (m : ℝ) (T : Tree) : population m 0 T = 1 := by simp [population]

theorem measurable_population (m : ℝ) (n : ℕ) : Measurable (population m n) :=
  ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_generation n)).div_const _

theorem measurable_increment (m : ℝ) (n : ℕ) : Measurable (increment m n) :=
  (measurable_population _ _).sub (measurable_population _ _)

theorem measurable_popLimit (m : ℝ) : Measurable (popLimit m) :=
  measurable_const.add (Measurable.tsum (fun n => measurable_increment m n))

theorem population_succ (m : ℝ) (n : ℕ) (T : Tree) :
    population m (n+1) T = (∑ i ∈ Finset.range (T []), population m n (below T [i])) / m := by
  simp [population,generation_succ,Nat.cast_sum,Finset.sum_div,pow_succ,div_div]

theorem limit_of_summable {m : ℝ} {T : Tree} (h : Summable (fun n => increment m n T)) :
    Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T)) := by
  have ht := tendsto_const_nhds.add h.hasSum.tendsto_sum_nat
  convert ht using 1
  · funext n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,← add_assoc,← ih]; unfold increment; ring
  · rfl

/-- Convergence at every possible descendant at once yields the additive
smoothing law of the *actual* population limit. -/
theorem popLimit_smoothing (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hc : ∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T))) :
    ∀ᵐ T ∂gw ν, popLimit m T = (∑ i ∈ Finset.range (T []), popLimit m (below T [i])) / m := by
  have allsub : ∀ᵐ T ∂gw ν, ∀ v, Tendsto (fun n => population m n (below T v)) atTop (𝓝 (popLimit m (below T v))) := by
    apply ae_all_iff.mpr; intro v
    exact (below_preserving ν v).quasiMeasurePreserving.tendsto_ae hc
  filter_upwards [hc,allsub] with T ht hs
  have hsum := tendsto_finset_sum (Finset.range (T [])) (fun i _ => hs [i])
  have he := ht.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique he
  simpa only [Function.comp_apply,population_succ] using hsum.div_const m

/-- A summable L¹ increment bound preserves the mean, rather than merely
yielding a nonnegative a.s. limit with possible loss of mass. -/
theorem popLimit_mean_of_increments (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hI : ∀ n, Integrable (increment m n) (gw ν))
    (hs : Summable (fun n => ∫ T, ‖increment m n T‖ ∂gw ν))
    (hzero : ∀ n, ∫ T, increment m n T ∂gw ν = 0)
    (hint : Integrable (fun T => ∑' n, increment m n T) (gw ν)) :
    ∫ T, popLimit m T ∂gw ν = 1 := by
  rw [show (fun T => popLimit m T) = (fun _ : Tree => (1:ℝ))+(fun T => ∑' n, increment m n T) from rfl,
    integral_add (integrable_const _) hint,← integral_tsum_of_summable_integral_norm hI hs]
  simp [hzero]

#print axioms popLimit_smoothing
#print axioms popLimit_mean_of_increments
end
end KiwiLean.S0012
