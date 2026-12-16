import KiwiLean.R398.StopWeights

/-!
# Scaled, pointwise block costs

A time increment of order u² and an angular increment of order u
cost u³ after subtraction of the moments away from the reflecting end.
Inside the reflecting layer, the uncentered cost is of order u².
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

theorem moment_weights {s : ℂ} (line : s.re = 1) {x ε : ℝ} (xp : 0 < x)
    (ep : 0 < ε) (small : ε ≤ 1) (gap : ε ≤ 2*π-x) :
    ‖first s x‖ ≤ momentA * ‖s‖ * weight ε x * distEnd x ^ 2 ∧
    ‖second s x‖ ≤ momentB * ‖s‖ * weight ε x * distEnd x := by
  have lo : 0 ≤ s.re := by linarith
  have wp := zero_lt_one.trans_le (weight_one xp ep small)
  have a : 0 < rightA := by unfold rightA;positivity
  have b : 0 < rightB := by unfold rightB rightA;positivity
  unfold momentA momentB distEnd
  rcases le_total x π with h|h
  · rw [min_eq_left (by linarith : x ≤ 2*π-x)]
    constructor
    · linarith only [first_small lo ⟨xp.le,h⟩,
        mul_le_mul_of_nonneg_left (weight_left xp ep) (by positivity : 0 ≤ ‖s‖*x),
        show 0 ≤ rightA * ‖s‖ * weight ε x * x ^ 2 by positivity]
    · linarith only [second_small lo xp h,
        mul_le_mul_of_nonneg_left (weight_left xp ep) (by positivity : 0 ≤ (1+π)*‖s‖),
        show 0 ≤ rightB * ‖s‖ * weight ε x * x by positivity]
  · rw [min_eq_right (by linarith : 2*π-x ≤ x)]
    have d := ep.trans_le gap
    have le : ε^4 ≤ (2*π-x)^3 :=
      (pow_le_pow_of_le_one ep.le small (by decide : 3 ≤ 4)).trans (pow_le_pow_left₀ ep.le gap 3)
    have v := (weight_right xp ep).trans (mul_le_mul_of_nonneg_left le wp.le)
    constructor
    · apply le_of_mul_le_mul_right _ d
      linarith only [first_right lo h (sub_pos.mp d),
        mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ rightA * ‖s‖),
        show 0 ≤ ‖s‖ * weight ε x * (2*π-x)^3 by positivity]
    · apply le_of_mul_le_mul_right _ (pow_pos d 2)
      linarith only [second_right lo h (sub_pos.mp d),
        mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ rightB * ‖s‖),
        show 0 ≤ (1+π) * ‖s‖ * weight ε x * (2*π-x)^3 by positivity]

def remainderK (K : ℝ) := 4 + 2*K*spaceA + K^3*spaceC
def layerK (K : ℝ) := 2 + 13*K^2

theorem remainderK_pos {K : ℝ} (p : 0 < K) : 0 < remainderK K := by
  have a := spaceA_pos
  have b := spaceC_pos
  unfold remainderK
  positivity

theorem layerK_pos (K : ℝ) : 0 < layerK K := by unfold layerK;positivity

theorem norm_le_size_four (s : ℂ) : ‖s‖ ≤ size s^4 :=
  (norm_le_size s).trans (le_self_pow₀ (size_one s) (by decide : (4:ℕ) ≠ 0))

theorem size_le_four (s : ℂ) : size s^2 ≤ size s^4 :=
  pow_le_pow_right₀ (size_one s) (by decide)

structure Jump (u K : ℝ) (z w : State) : Prop where
  elapsed : 0 ≤ dt z w
  tick : dt z w ≤ 2*u^2
  angle : |dx z w| ≤ K*u

namespace Jump

variable {z w : State} {u K ε : ℝ} (step : Jump u K z w)

include step

theorem segment_bounds (far : 2*K*u ≤ z.angle) (gap : ε ≤ 2*π-z.angle)
    (small : 2*K*u ≤ ε) {t : ℝ} (ht : t ∈ uIcc z.angle w.angle) :
    z.angle ≤ 2*t ∧ ε ≤ 2*(2*π-t) := by
  obtain ⟨l,r⟩ := abs_le.mp ((abs_sub_left_of_mem_uIcc ht).trans step.angle)
  constructor <;> linarith

theorem layer {s : ℂ} (line : s.re = 1)
    (small : 2*K*u ≤ 1) (near : z.angle ≤ 2*K*u) :
    ‖signal s w - signal s z‖ ≤ layerK K * size s ^ 4 * u ^ 2 := by
  have b : w.angle ≤ 3*K*u := by
    have h := (abs_le.mp step.angle).2
    unfold dx at h
    linarith
  have x2 := pow_le_pow_left₀ z.range.1 near 2
  have y2 := pow_le_pow_left₀ w.range.1 b 2
  have est := reflecting_bound line step.elapsed (by linarith [Real.two_le_pi])
    (by linarith [Real.two_le_pi])
  have sum : dt z w + w.angle^2 + z.angle^2 ≤ layerK K * u^2 := by
    unfold layerK
    linarith only [step.tick,x2,y2]
  exact est.trans (by
    linarith only [mul_le_mul (norm_le_size_four s) sum
      (by have p := step.elapsed;positivity) (by positivity)])

end Jump

end
end KiwiLean.R398.Arm.Transform.Stop
