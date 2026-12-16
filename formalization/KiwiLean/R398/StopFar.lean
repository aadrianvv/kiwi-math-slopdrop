import KiwiLean.R398.StopScaled

/-!
# The cubic residual outside the reflecting layer
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

theorem Jump.far {s : ℂ} (line : s.re = 1) {u K ε : ℝ} {z w : State}
    (step : Jump u K z w) (up : 0 < u) (us : u ≤ 1) (kp : 0 < K) (ep : 0 < ε)
    (small : ε ≤ 1) (tiny : 2*K*u ≤ ε) (far : 2*K*u ≤ z.angle) (gap : ε ≤ 2*π-z.angle) :
    ‖residual s z w‖ ≤ remainderK K * size s ^ 4 * (weight ε z.angle * u^3) := by
  have xp : 0 < z.angle := lt_of_lt_of_le (by positivity) far
  have wp := weight_one xp ep small
  have wn := zero_lt_one.trans_le wp
  have ap := spaceA_pos
  have cp := spaceC_pos
  have seg : uIcc z.angle w.angle ⊆ Ioo (0:ℝ) (2*π) := by
    intro t ht
    obtain ⟨l,r⟩ := step.segment_bounds far gap tiny ht
    exact ⟨by linarith,by linarith⟩
  have wt (t : ℝ) (ht : t ∈ uIcc z.angle w.angle) :=
    spatial_weights line xp ep small (step.segment_bounds far gap tiny ht).1
      (step.segment_bounds far gap tiny ht).2
  have g := residual_bound line step.elapsed seg
    (by positivity : 0 ≤ spaceC * size s ^ 2 * weight ε z.angle)
    (fun t ht => (wt t ht).1) (fun t ht => (wt t ht).2)
  have dn := step.elapsed
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dn step.tick 2) (sq_nonneg ‖s‖)
  have m := mul_le_mul (mul_le_mul_of_nonneg_left step.tick (norm_nonneg s))
    (mul_le_mul_of_nonneg_left step.angle
      (by positivity : 0 ≤ spaceA * ‖s‖ * weight ε z.angle)) (by positivity) (by positivity)
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) step.angle 3)
    (by positivity : 0 ≤ spaceC * size s^2 * weight ε z.angle)
  have s4 := (norm_sq_le_size s).trans (size_le_four s)
  have ts := mul_le_mul_of_nonneg_right (mul_le_mul s4 (us.trans wp) up.le (by positivity))
    (pow_nonneg up.le 3)
  have ms := mul_le_mul_of_nonneg_right s4
    (by positivity : 0 ≤ K*spaceA*weight ε z.angle*u^3)
  have rs := mul_le_mul_of_nonneg_right (size_le_four s)
    (by positivity : 0 ≤ K^3*spaceC*weight ε z.angle*u^3)
  unfold remainderK
  linarith only [g,t,m,r,ts,ms,rs]

theorem coefficient_bounds {s : ℂ} (line : s.re = 1) {z : State} {ε : ℝ}
    (xp : 0 < z.angle) (ep : 0 < ε) (small : ε ≤ 1) (gap : ε ≤ 2*π-z.angle) :
    ‖linearCoef s z‖ ≤ momentA * size s ^ 4 * weight ε z.angle * distEnd z.angle ^ 2 ∧
    ‖quadraticCoef s z‖ ≤ momentB * size s ^ 4 * weight ε z.angle * distEnd z.angle := by
  have wp := zero_lt_one.trans_le (weight_one xp ep small)
  have dp := distEnd_pos (show z.angle ∈ Ioo (0:ℝ) (2*π) from ⟨xp,by linarith⟩)
  have ap := momentA_pos
  have bp := momentB_pos
  obtain ⟨a,b⟩ := moment_weights line xp ep small gap
  rw [linearCoef,quadraticCoef,norm_mul,norm_mul]
  constructor
  · apply (mul_le_of_le_one_left (norm_nonneg _) (decay_le line z.elapsed)).trans
    apply a.trans
    have := norm_le_size_four s
    gcongr
  · apply (mul_le_of_le_one_left (norm_nonneg _) (decay_le line z.elapsed)).trans
    rw [norm_div,Complex.norm_ofNat]
    apply (show ‖second s z.angle‖ / 2 ≤ ‖second s z.angle‖ from by
      linarith [norm_nonneg (second s z.angle)]).trans
    apply b.trans
    have := norm_le_size_four s
    gcongr

end
end KiwiLean.R398.Arm.Transform.Stop
