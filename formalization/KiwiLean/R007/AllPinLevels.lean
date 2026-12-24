import KiwiLean.R007.PinRectangleLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! A fixed pin displacement is not a new spectral problem. Translating every pin
box in the comparison by minus this displacement leaves the field, its normalization
and the required estimates untouched. Thus the same exponent works simultaneously at
every signed endpoint level, and the leading amplitude keeps the probability's
log-concavity. This addresses endpoint-scale perturbations, not the slower soft walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

theorem all_pin_prefactors {F : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ}
    (scale : ∀ t, 0 < a t) (mon : ∀ t, Monotone (F t))
    (pl : ∀ t x y u : ℝ, 0 ≤ u → u ≤ 1 →
      F t x^u * F t y^(1-u) ≤ F t (u*x+(1-u)*y))
    (sand : ∀ l r : ℝ, l < r → ∀ᶠ t in atTop, a t * F t (-r) ≤ B l r t ∧ B l r t ≤ a t * F t (-l))
    (limit : ∀ l r : ℝ, l < r → ∃ z, 0 < z ∧ Tendsto (B l r) atTop (𝓝 z)) :
    ∃ C : ℝ → ℝ, (∀ d, 0 < C d) ∧ Monotone C ∧
      (∀ d, Tendsto (fun t => a t * F t d) atTop (𝓝 (C d))) ∧
      ∀ x y u : ℝ, 0 ≤ u → u ≤ 1 → C x^u*C y^(1-u) ≤ C (u*x+(1-u)*y) := by
  have one (d : ℝ) : ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => a t * F t d) atTop (𝓝 c) := by
    have H := rectangle_prefactor_transfer (F:=fun t x => F t (d+x)) (a:=a)
      (B:=fun l r t => B (l-d) (r-d) t) scale (fun t => fun _ _ h => mon t (by linarith))
      (fun t x y u hu hv => by
        simpa only [show u*(d+x)+(1-u)*(d+y) = d+(u*x+(1-u)*y) by ring] using pl t (d+x) (d+y) u hu hv)
      (fun l r h => by
        simpa only [show -(r-d)=d+(-r) by ring, show -(l-d)=d+(-l) by ring] using sand (l-d) (r-d) (sub_lt_sub_right h d))
      (fun l r h => limit (l-d) (r-d) (sub_lt_sub_right h d))
    simpa only [add_zero] using H
  choose C hc h using one
  refine ⟨C,hc,fun x y hxy => le_of_tendsto_of_tendsto (h x) (h y) (Eventually.of_forall fun t =>
    mul_le_mul_of_nonneg_left (mon t hxy) (scale t).le),h,?_⟩
  intro x y u hu hu'
  apply le_of_tendsto_of_tendsto (((h x).rpow_const (.inr hu)).mul ((h y).rpow_const (.inr (sub_nonneg.mpr hu'))))
    (h (u*x+(1-u)*y))
  filter_upwards [(h x).eventually (lt_mem_nhds (hc x)), (h y).eventually (lt_mem_nhds (hc y))] with t hx hy
  have hx' : 0 ≤ F t x := (pos_of_mul_pos_right hx (scale t).le).le
  have hy' : 0 ≤ F t y := (pos_of_mul_pos_right hy (scale t).le).le
  rw [Real.mul_rpow (scale t).le hx',Real.mul_rpow (scale t).le hy',mul_mul_mul_comm,
    ←Real.rpow_add (scale t),show u+(1-u)=1 by ring,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (pl t x y u hu hu') (scale t).le

#print axioms all_pin_prefactors
end KiwiLean.R007.Gaussian
