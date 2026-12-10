module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

open scoped Topology
open Filter
namespace KiwiLean.Wave36_4

/-- Rational tests suffice to convert stabilized coordinates to ranks.
This also allows convergent, not necessarily eventual-constant,
coordinates. It is pathwise, so no independence at the random endpoint
is needed. -/
theorem rank_bracketing {F : ℕ → ℝ → ℝ} (hmono : ∀ n, Monotone (F n))
    (htest : ∀ q : ℚ, 0 < q → Tendsto (fun n => F n q) atTop (𝓝 (q:ℝ)))
    {x : ℝ} (hx : 0 < x) {u : ℕ → ℝ} (hU : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have H : max l 0 < x := max_lt hl hx
    obtain ⟨q,hq0,hqx⟩ := exists_rat_btwn H
    have hq : (0:ℚ) < q := by exact_mod_cast (lt_of_le_of_lt (le_max_right l 0) hq0)
    have hlq : l < (q:ℝ) := (le_max_left l 0).trans_lt hq0
    filter_upwards [(htest q hq).eventually_const_lt hlq,hU.eventually_const_lt hqx] with n hn hu
    exact hn.trans_le (hmono n hu.le)
  · intro r hr
    obtain ⟨q,hxq,hqr⟩ := exists_rat_btwn hr
    have hq : (0:ℚ) < q := by exact_mod_cast hx.trans hxq
    filter_upwards [(htest q hq).eventually_lt_const hqr,hU.eventually_lt_const hxq] with n hn hu
    exact (hmono n hu.le).trans_lt hn


/-- The horizontal and vertical Busemann threshold tests determine
the limit of the respective extremal first coordinates. -/
theorem tendsto_of_rational_thresholds {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, u n < q ↔ a < q) :
    Tendsto u atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨q,hq0,hqa⟩ := exists_rat_btwn (max_lt hl ha)
    have hq : (0:ℚ) < q := by exact_mod_cast (lt_of_le_of_lt (le_max_right l 0) hq0)
    filter_upwards [h q hq] with n hn
    have H : (q:ℝ) ≤ u n := le_of_not_gt (fun H => not_lt_of_ge hqa.le (hn.mp H))
    exact ((le_max_left l 0).trans_lt hq0).trans_le H
  · intro r hr
    obtain ⟨q,haq,hqr⟩ := exists_rat_btwn hr
    have hq : (0:ℚ) < q := by exact_mod_cast ha.trans haq
    filter_upwards [h q hq] with n hn
    exact (hn.mpr haq).trans hqr

#print axioms rank_bracketing
#print axioms tendsto_of_rational_thresholds
end KiwiLean.Wave36_4
