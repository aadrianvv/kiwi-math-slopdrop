import KiwiLean.R398.StopMoments

/-!
# The complex drift estimate (13) from real angular moments

The charge on a history cell includes its probability of being reached.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def farK (K D : ℝ) := remainderK K + D*momentA + D*momentB
def driftK (K D : ℝ) := max (2*K*layerK K) (farK K D)

theorem driftK_pos {K : ℝ} (p : 0 < K) (D : ℝ) : 0 < driftK K D :=
  lt_max_of_lt_left (mul_pos (by positivity) (layerK_pos K))

theorem Block.price_nonneg (B : Block) {ε : ℝ} (ep : 0 < ε) : 0 ≤ B.price ε := by
  have w := B.work_nonneg ε
  have u := mesh_pos ep
  have xp : 0 < max B.start.angle (mesh ε) := lt_max_of_lt_right u
  unfold price occupation
  positivity

namespace Moments

variable {B : Block} {K D ε : ℝ} (h : Moments B ε K D)
include h

theorem far_drift (test : B.Testable) (active : B.Active) (kp : 1 ≤ K) (ep : 0 < ε)
    (small : ε ≤ 1) (tiny : 2*K*mesh ε ≤ ε) (far : 2*K*mesh ε ≤ B.start.angle)
    {s : ℂ} (line : s.re = 1) :
    ‖B.delta (signal s)‖ ≤ farK K D * size s ^ 4 * B.price ε := by
  have up := mesh_pos ep
  have us : mesh ε ≤ 1 := pow_le_one₀ ep.le small
  have pos := zero_lt_one.trans_le kp
  have le : mesh ε ≤ B.start.angle := by nlinarith
  have xp := up.trans_le le
  have wp := zero_lt_one.trans_le (weight_one xp ep small)
  have ap := momentA_pos
  have bp := momentB_pos
  obtain ⟨a,b⟩ := coefficient_bounds (z := B.start) line xp ep small h.gap
  have r : ‖∫ ω in B.cell, residual s B.start (B.next ω) ∂siteLaw critical‖ ≤
      remainderK K * size s ^ 4 * (weight ε B.start.angle * mesh ε^3) * B.mass :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω mem =>
      (h.jump ω mem).far line up us pos ep small tiny far h.gap
  rw [test.integrate s,far_price active ep le]
  apply (norm_add_le _ _).trans
  apply (add_le_add r (norm_add_le _ _)).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have aa := mul_le_mul_of_nonneg_right a (abs_nonneg (B.mean (centered B.start)))
  have bb := mul_le_mul_of_nonneg_right b (abs_nonneg (B.mean (variance B.start)))
  have ax := mul_le_mul_of_nonneg_left (h.first far)
    (by positivity : 0 ≤ momentA * size s^4 * weight ε B.start.angle)
  have bx := mul_le_mul_of_nonneg_left (h.second far)
    (by positivity : 0 ≤ momentB * size s^4 * weight ε B.start.angle)
  unfold farK
  linarith only [aa,bb,ax,bx]

theorem near_drift (active : B.Active) (kp : 1 ≤ K) (ep : 0 < ε)
    (small : ε ≤ 1) (tiny : 2*K*mesh ε ≤ ε) (near : B.start.angle ≤ 2*K*mesh ε)
    {s : ℂ} (line : s.re = 1) :
    ‖B.delta (signal s)‖ ≤ 2*K*layerK K * size s ^ 4 * B.price ε := by
  have r : ‖B.delta (signal s)‖ ≤ layerK K * size s^4 * mesh ε^2 * B.mass :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω mem =>
      (h.jump ω mem).layer line (tiny.trans small) near
  have lp := layerK_pos K
  linarith only [r,mul_le_mul_of_nonneg_left (near_price active ep kp near)
    (by positivity : 0 ≤ layerK K * size s^4)]

theorem drift (test : B.Testable) (active : B.Active) (kp : 1 ≤ K) (ep : 0 < ε)
    (small : ε ≤ 1) (tiny : 2*K*mesh ε ≤ ε) {s : ℂ} (line : s.re = 1) :
    ‖B.delta (signal s)‖ ≤ driftK K D * size s ^ 4 * B.price ε := by
  have pn := B.price_nonneg ep
  rcases le_total B.start.angle (2*K*mesh ε) with near|far
  · exact (h.near_drift active kp ep small tiny near line).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) pn)
  · exact (h.far_drift test active kp ep small tiny far line).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) pn)

end Moments

end
end KiwiLean.R398.Arm.Transform.Stop
