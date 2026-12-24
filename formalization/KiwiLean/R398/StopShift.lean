import KiwiLean.R398.StopBounce

/-!
# Transporting tip moments to angular moments

The useful constant in the centered first moment must be independent
of K, since K will subsequently be taken large to absorb its error.
We also obtain an independent bound on the second moment error.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem cot_distEnd {x : ℝ} (h : x ∈ Ioo (0:ℝ) (2*π)) :
    |cot (x/2)| * distEnd x ≤ π ∧ distEnd x ≤ π := by
  rcases le_total x π with le|ge
  · rw [distEnd,min_eq_left (by linarith : x ≤ 2*π-x)]
    exact ⟨(cot_left h.1 le).1,le⟩
  · rw [distEnd,min_eq_right (by linarith : 2*π-x ≤ x)]
    exact ⟨(cot_right ge h.2).1,by linarith⟩

theorem angular_error {u d a v t w A : ℝ} (dp : 0 < d) (tp : 0 ≤ t)
    (cot : |a| * d ≤ π) (small : A*u ≤ d)
    (shift : |v - a*t - w| * d^2 ≤ A*u*t) :
    |v - w| * d ≤ (π+1)*t := by
  have triangle : |v-w| ≤ |v-a*t-w| + |a| * t := by
    have e := abs_add_le (v-a*t-w) (a*t)
    rwa [show v-a*t-w+a*t = v-w by ring,abs_mul,abs_of_nonneg tp] at e
  apply le_of_mul_le_mul_right _ dp
  linarith only [mul_le_mul_of_nonneg_right triangle (sq_nonneg d),shift,
    mul_le_mul_of_nonneg_right small tp,mul_le_mul_of_nonneg_right cot (mul_nonneg tp dp.le)]

theorem square_error {u d v t w : ℝ} (up : 0 < u) (dist : 2*u ≤ d)
    (clock : t ≤ 2*u^2) (tip : |w| ≤ 2*u) (err : |v-w| * d ≤ (π+1)*t) :
    |v^2-w^2| * d ≤ 2*(π+1)*(5+π)*u^3 := by
  have dp : 0 < d := by linarith
  have e : |v-w| * d ≤ 2*(π+1)*u^2 := by
    linarith only [err,mul_le_mul_of_nonneg_left clock (by positivity : 0 ≤ π+1)]
  have a : |v-w| ≤ (π+1)*u := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [e,mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ (π+1)*u)]
  have b : |v+w| ≤ (5+π)*u := by
    have q := abs_add_le (v-w) (2*w)
    rw [show v-w+2*w = v+w by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at q
    linarith only [q,tip,a]
  rw [sq_sub_sq,abs_mul]
  linarith only [mul_le_mul e b (abs_nonneg _) (by positivity)]

namespace Driving

variable {B : Block} {ε K A : ℝ} {w : Config → ℝ} (drv : Driving B ε K A w)
include drv

theorem centered_error (ep : 0 < ε) (ap : 0 ≤ A) (far : 2*K*mesh ε ≤ B.start.angle)
    (ω : Config) (mem : ω ∈ B.cell) :
    |centered B.start (B.next ω) - w ω| * distEnd B.start.angle ^ 2 ≤ 2*A*mesh ε^3 := by
  have u := mesh_pos ep
  linarith only [drv.shift far ω mem,
    mul_le_mul_of_nonneg_left (drv.jump ω mem).tick (mul_nonneg ap u.le)]

theorem variance_error (ep : 0 < ε) (kp : 1 ≤ K) (ak : A ≤ K) (thin : 2*K*mesh ε ≤ ε)
    (far : 2*K*mesh ε ≤ B.start.angle) (ω : Config) (mem : ω ∈ B.cell) :
    |dx B.start (B.next ω)^2 - w ω ^ 2| * distEnd B.start.angle ≤
      2*(π+1)*(5+π)*mesh ε^3 := by
  have u := mesh_pos ep
  have d : 2*K*mesh ε ≤ distEnd B.start.angle := le_min far (thin.trans drv.gap)
  have dp := (show 0 < 2*K*mesh ε by have := zero_lt_one.trans_le kp;positivity).trans_le d
  have h : B.start.angle ∈ Ioo (0:ℝ) (2*π) :=
    ⟨dp.trans_le (min_le_left _ _),sub_pos.mp (ep.trans_le drv.gap)⟩
  have j := drv.jump ω mem
  apply square_error u (by nlinarith) j.tick (drv.tip ω mem)
  exact angular_error dp j.elapsed (cot_distEnd h).1 (by nlinarith) (drv.shift far ω mem)

end Driving

end
end KiwiLean.R398.Arm.Transform.Stop
