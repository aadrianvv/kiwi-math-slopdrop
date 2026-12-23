import KiwiLean.S0012.Generation
import KiwiLean.S0012.GaltonWatson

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
  unfold population
  rw [generation_succ,Nat.cast_sum,pow_succ,←Finset.sum_div,div_div]

#print axioms measurable_popLimit
#print axioms population_succ
end
end KiwiLean.S0012
