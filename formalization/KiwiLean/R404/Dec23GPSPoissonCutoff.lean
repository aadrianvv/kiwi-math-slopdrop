import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Quantitative Bernoulli-to-Poisson transfer for the independently marked
sites of a fixed pivotal cutoff. The deterministic array can be any finite
configuration and the test weights can vary arbitrarily with the mesh.
The remaining pivotal input is convergence of its compensated intensity,
not convergence of the marked point process. -/
noncomputable section
open Real Filter
open scoped Topology BigOperators
namespace KiwiLean.R404.GPSPoisson

theorem log_cell_bound {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) :
    |a + Real.log (1-a)| ≤ 2*a^2 := by
  have sm : |a| < 1 := by rw [abs_of_nonneg ha]; linarith
  have h := Real.abs_log_sub_add_sum_range_le sm 1
  have H : |a + Real.log (1-a)| ≤ a^2 / (1-a) := by
    simpa [abs_of_nonneg ha] using h
  refine H.trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr ?_)
  nlinarith only [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-2*a by linarith)]

theorem log_product_bound {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hhalf : u ≤ 1/2) (hw : ∀ i ∈ S, w i ∈ Set.Icc (0:ℝ) 1) :
    |u*(∑ i ∈ S, w i) + Real.log (∏ i ∈ S, (1-u*w i))| ≤
      2*u*(u*(∑ i ∈ S, w i)) := by
  have hp (i) (hi : i ∈ S) : 0 ≤ u*w i ∧ u*w i ≤ u :=
    ⟨mul_nonneg hu (hw i hi).1,mul_le_of_le_one_right hu (hw i hi).2⟩
  have hpos (i) (hi : i ∈ S) : 0 < 1-u*w i := by linarith [(hp i hi).2]
  rw [Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ S, |u*w i+Real.log (1-u*w i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (2*u)*(u*w i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := hp i hi
      have H := (log_cell_bound hh.1 (hh.2.trans hhalf))
      refine H.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_right hh.2 hh.1]
    _ = _ := by rw [Finset.mul_sum]

/-- At each mesh let u be the probability that a given eligible site is
marked, and 1-w its Laplace test value. The product is its exact finite
Laplace transform; the limit is the Poisson Laplace functional. -/
theorem tendsto_laplace_product {ι : Type*} (S : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    {u : ℕ → ℝ} {a : ℝ} (hu : ∀ n, 0 ≤ u n) (hu0 : Tendsto u atTop (𝓝 0))
    (hw : ∀ n i, i ∈ S n → w n i ∈ Set.Icc (0:ℝ) 1)
    (hint : Tendsto (fun n => u n * ∑ i ∈ S n, w n i) atTop (𝓝 a)) :
    Tendsto (fun n => ∏ i ∈ S n, (1-u n*w n i)) atTop (𝓝 (Real.exp (-a))) := by
  let L := fun n => ∏ i ∈ S n, (1-u n*w n i)
  let A := fun n => u n * ∑ i ∈ S n, w n i
  have small := hu0.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
  have vanish : Tendsto (fun n => 2*u n*A n) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,A] using (hu0.const_mul 2).mul hint
  have err : Tendsto (fun n => A n + Real.log (L n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ vanish
    filter_upwards [small] with n hn
    exact log_product_bound (S n) (w n) (hu n) hn.le (hw n)
  have lg : Tendsto (fun n => Real.log (L n)) atTop (𝓝 (-a)) := by
    simpa only [zero_sub,add_sub_cancel_left] using err.sub (show Tendsto A atTop (𝓝 a) from hint)
  have converge := Real.continuous_exp.continuousAt.tendsto.comp lg
  apply converge.congr'
  filter_upwards [small] with n hn
  change Real.exp (Real.log (L n)) = L n
  apply Real.exp_log
  apply Finset.prod_pos
  intro i hi
  have bound := mul_le_of_le_one_right (hu n) (hw n i hi).2
  linarith

#print axioms log_product_bound
#print axioms tendsto_laplace_product
end KiwiLean.R404.GPSPoisson
