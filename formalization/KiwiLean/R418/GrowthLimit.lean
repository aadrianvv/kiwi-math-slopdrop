import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

/-! Analytic endpoint of R418 §§7–8: if the orbit series converges throughout
its lower-rate disk, the lower root-growth rate is an actual limit (including
infinite rate and zero rate). This applies to both ordinary and normalized
exponential orbit counts. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal Topology

noncomputable def rootRate (a : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ((a n ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)

/-- Convergence of a nonnegative series at reciprocal radius forces an eventual
root bound at that reciprocal radius. -/
lemma eventually_root_le_of_summable {a : ℕ → ℝ≥0} {r : ℝ≥0} (hr : 0 < r)
    (h : Summable (fun n : ℕ => a n / r^n)) :
    ∀ᶠ n in atTop, rootRate a n ≤ (r : ℝ≥0∞) := by
  have ht := NNReal.tendsto_atTop_zero_of_summable h
  have hsmall : ∀ᶠ n in atTop, a n / r^n < 1 := (tendsto_order.1 ht).2 1 zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : a n ≤ r^n := by
    have H := (div_lt_iff₀ (pow_pos hr n)).mp hn
    simpa only [one_mul] using H.le
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  unfold rootRate
  rw [ENNReal.coe_le_coe]
  calc
    a n ^ (1 / (n : ℝ)) ≤ (r^n) ^ (1 / (n : ℝ)) := NNReal.rpow_le_rpow hn' (by positivity)
    _ = r := by rw [← NNReal.rpow_natCast_mul, mul_one_div_cancel (ne_of_gt hnp), NNReal.rpow_one]

/-- If the lower rate is A and the series converges at every reciprocal radius
r > A, then the upper rate is no larger than A. The limit therefore exists in
[0,∞], with no assumed finiteness of A. -/
theorem root_rate_limit_of_series (a : ℕ → ℝ≥0)
    (h : ∀ r : ℝ≥0, liminf (rootRate a) atTop < (r : ℝ≥0∞) →
      Summable (fun n : ℕ => a n / r^n)) :
    Tendsto (rootRate a) atTop (𝓝 (liminf (rootRate a) atTop)) := by
  apply tendsto_of_le_liminf_of_limsup_le le_rfl
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hb
  have hrTop : r ≠ ⊤ := ne_of_lt (hr₂.trans_le le_top)
  have hrPos : 0 < r.toNNReal := by
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal hrTop]
    exact bot_le.trans_lt hr₁
  have hsum : Summable (fun n : ℕ => a n / (r.toNNReal)^n) :=
    h r.toNNReal (by rwa [ENNReal.coe_toNNReal hrTop])
  filter_upwards [eventually_root_le_of_summable hrPos hsum] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal hrTop])

end KiwiLean.R418
