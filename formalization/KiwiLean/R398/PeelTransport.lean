import KiwiLean.R398.PeelImpulse

/-!
# Transport along a block of arbitrary length

A mark follows the angular Herglotz step, except when it is
swallowed by a short replacement arc at the tip. Starting at
distance at least 32u rules out swallowing by induction and
sums the first-order approximation (6), including partial blocks.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure AngleStep (u a b δ : ℝ) : Prop where
  elapsed : 0 ≤ δ
  jump : |b-a| ≤ u
  motion : Impulse u a b δ ∨ (|a| ≤ 4*u ∧ a ≤ b)

theorem AngleStep.left {u a b δ : ℝ} (h : AngleStep u a b δ)
    (small : u ≤ 1/100) (near : a ≤ 1/2) : a ≤ b := by
  rcases h.motion with imp|reset
  · exact imp.left small h.jump near
  · exact reset.2

inductive Transport (u v : ℝ) : ℝ → ℝ → Prop where
  | start : Transport u v v 0
  | next {a b t δ : ℝ} (prev : Transport u v a t) (step : AngleStep u a b δ) :
      Transport u v b (t+δ)

namespace Transport

variable {u v b t d : ℝ}

theorem elapsed (h : Transport u v b t) : 0 ≤ t := by
  induction h with
  | start => exact le_rfl
  | next _ step ih => exact add_nonneg ih step.elapsed

theorem small_motion (up : 0 < u) (wide : 32*u ≤ d) (time : t ≤ 2*u^2)
    (est : |b-v| * d ≤ 8*t) : |b-v| ≤ u := by
  have dp : 0 < d := by linarith
  apply le_of_mul_le_mul_right _ dp
  linarith only [est,time,mul_le_mul_of_nonneg_left wide up.le,sq_nonneg u]

theorem far (h : Transport u v b t) (up : 0 < u) (wide : 32*u ≤ d)
    (dist : d ≤ distEnd v) (time : t ≤ 2*u^2) :
    |b-v| * d ≤ 8*t ∧ |b-v-kernel v*t| * d^2 ≤ 384*u*t := by
  have dp : 0 < d := by linarith
  induction h with
  | start => simp
  | @next a b t δ prev step ih =>
    have early : t ≤ 2*u^2 := by linarith only [time,step.elapsed]
    obtain ⟨distA,errA⟩ := ih early
    have close := small_motion up wide early distA
    have imp : Impulse u a b δ := by
      rcases step.motion with m|reset
      · exact m
      · exfalso
        linarith only [(abs_le.mp close).1,(abs_le.mp reset.1).2,
          (le_min_iff.mp dist).1,up,wide]
    obtain ⟨distB,errB⟩ := imp.far up wide dist close step.jump
    constructor
    · have triangle := abs_sub_le b a v
      linarith only [distA,distB,mul_le_mul_of_nonneg_right triangle dp.le]
    · have triangle := abs_add_le (b-a-kernel v*δ) (a-v-kernel v*t)
      rw [show b-a-kernel v*δ+(a-v-kernel v*t) = b-v-kernel v*(t+δ) by ring] at triangle
      linarith only [errA,errB,mul_le_mul_of_nonneg_right triangle (sq_nonneg d)]

theorem far_motion (h : Transport u v b t) (up : 0 < u) (wide : 32*u ≤ distEnd v)
    (time : t ≤ 2*u^2) : |b-v| ≤ u :=
  small_motion up wide time (h.far up wide le_rfl time).1

end Transport
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
