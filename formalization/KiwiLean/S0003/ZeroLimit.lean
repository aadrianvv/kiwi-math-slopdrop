import KiwiLean.S0003.Bonferroni
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Factorial moment convergence implies convergence of the zero-count
probability, by finite alternating sums. The index filter is arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

lemma exponential_series (u : ℝ) :
    HasSum (fun k : ℕ => u^k/(k.factorial:ℝ)) (exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

lemma alternating_limit (u : ℝ) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (m+1),
      (-1:ℝ)^k * (u^k/(k.factorial:ℝ))) atTop (𝓝 (exp (-u))) := by
  have E := (exponential_series (-u)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply E.congr'
  filter_upwards with m
  exact Finset.sum_congr rfl fun k _ => by rw [←mul_div_assoc,←mul_pow,neg_one_mul]

theorem zero_limit {ι : Type*} {l : Filter ι} {u : ℝ} {a : ι → ℕ → ℝ} {v : ι → ℝ}
    (moment_limit : ∀ k, Tendsto (fun i => a i k) l (𝓝 (u^k/(k.factorial:ℝ))))
    (control : ∀ i m, |v i-∑ k ∈ Finset.range (m+1), (-1:ℝ)^k * a i k| ≤ a i m) :
    Tendsto v l (𝓝 (exp (-u))) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  have H := (exponential_series u).summable.tendsto_atTop_zero
  have P : 0 < ε/4 := by positivity
  obtain ⟨m,r,b⟩ := (((alternating_limit u).eventually (Metric.ball_mem_nhds _ P)).and
    (H.eventually (gt_mem_nhds P))).exists
  have K : Tendsto (fun i => ∑ k ∈ Finset.range (m+1), (-1:ℝ)^k*a i k) l
      (𝓝 (∑ k ∈ Finset.range (m+1), (-1:ℝ)^k*(u^k/(k.factorial:ℝ)))) :=
    tendsto_finsetSum _ (fun k _ => (moment_limit k).const_mul _)
  filter_upwards [K.eventually (Metric.ball_mem_nhds _ P),(moment_limit m).eventually
    (Metric.ball_mem_nhds _ P)] with i hi e
  have A := control i m
  rw [Real.dist_eq,abs_lt] at hi e r
  change u^m/(m.factorial:ℝ) < ε/4 at b
  rw [abs_le] at A
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end KiwiLean.S0003
