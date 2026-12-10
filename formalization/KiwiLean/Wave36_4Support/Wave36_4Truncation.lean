module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

open scoped Topology
open Filter
namespace KiwiLean.Wave36_4

/-- Controlling the tail of the target by the truncated tail of a
dominating statistic transfers convergence of truncated means. The
dominating statistic can be replaced in law by one with known mean. -/
theorem tendsto_mean_from_truncations
    (x y : ℕ → ℝ) (clipX clipY : ℕ → ℕ → ℝ)
    (xLim yLim : ℝ) (limitClipX limitClipY : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 xLim))
    (hX : ∀ k, Tendsto (clipX k) atTop (𝓝 (limitClipX k)))
    (hY : ∀ k, Tendsto (clipY k) atTop (𝓝 (limitClipY k)))
    (hXlim : Tendsto limitClipX atTop (𝓝 xLim))
    (hYlim : Tendsto limitClipY atTop (𝓝 yLim))
    (hlo : ∀ k n, clipY k n ≤ y n)
    (hhi : ∀ k n, y n - clipY k n ≤ x n - clipX k n) :
    Tendsto y atTop (𝓝 yLim) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨k,hk⟩ := (hYlim.eventually_const_lt hl).exists
    filter_upwards [(hY k).eventually_const_lt hk] with n hn
    exact hn.trans_le (hlo k n)
  · intro r hr
    have H := hYlim.add ((tendsto_const_nhds (x := xLim)).sub hXlim)
    rw [sub_self,add_zero] at H
    obtain ⟨k,hk⟩ := (H.eventually_lt_const hr).exists
    have HH := (hY k).add (hx.sub (hX k))
    filter_upwards [HH.eventually_lt_const hk] with n hn
    have hu := hhi k n
    linarith

/- The tail comparison used before integrating; for nonnegative
statistics min is clipping at the chosen cutoff. -/
theorem clipped_tail_dominated {y h k : ℝ} (hh : y ≤ h) :
    y-min y k ≤ h-min h k := by
  rcases le_total y k with hy | hy <;> rcases le_total h k with hk | hk
  · rw [min_eq_left hy,min_eq_left hk,sub_self,sub_self]
  · rw [min_eq_left hy,min_eq_right hk,sub_self]
    linarith
  · rw [min_eq_right hy,min_eq_left hk,sub_self]
    linarith
  · rw [min_eq_right hy,min_eq_right hk]
    linarith

#print axioms tendsto_mean_from_truncations
end KiwiLean.Wave36_4
