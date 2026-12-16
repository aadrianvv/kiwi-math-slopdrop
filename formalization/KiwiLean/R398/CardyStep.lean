import KiwiLean.R398.CardyTaylor

/-!
# Uniform expansion on a physical block

The input for each auxiliary mark is its displacement from (6). The
tip can move by order u while the transported marks move by order u².
Their mixed contribution is consequently cubic.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def markK (L A : ℝ) := 2*L + A
def spanK (L A : ℝ) := 2 + markK L A
def rowK (L A : ℝ) := 8*L + L*spanK L A*markK L A + L*A

def Move (z y : Triple) (w t u A : ℝ) : Prop :=
  ‖y - shift z w - t • field z‖ ≤ A*u^3

namespace Patch

variable {p z y : Triple} {r L A u t w : ℝ} (H : Patch p r L)
include H

theorem mark_bound (ap : 0 ≤ A) (up : 0 < u) (small : u ≤ 1) (hz : z ∈ closedBall p r)
    (time : t ∈ Icc (0:ℝ) (2*u^2)) (move : Move z y w t u A) :
    ‖y - shift z w‖ ≤ markK L A * u^2 := by
  have lp := zero_le_one.trans H.one
  have h := (norm_sub_le_norm_sub_add_norm_sub (y-shift z w) (t • field z) 0)
  rw [sub_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg time.1] at h
  have d := mul_le_mul time.2 (H.vector _ hz) (norm_nonneg _) (by positivity)
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one up.le small (by decide : 2 ≤ 3)) ap
  unfold markK
  unfold Move at move
  linarith only [h,d,f,move]

theorem directional_error (hz : z ∈ closedBall p r) (move : Move z y w t u A) :
    |fderiv ℝ Phi z (y-shift z w) + 3*curvature z*t| ≤ L*(A*u^3) := by
  have e := (fderiv ℝ Phi z).le_of_opNorm_le (H.bound z hz) (y - shift z w - t • field z)
  rw [map_sub,map_smul,field_identity (H.inside hz),smul_eq_mul,Real.norm_eq_abs] at e
  rw [show fderiv ℝ Phi z (y-shift z w)+3*curvature z*t =
    fderiv ℝ Phi z (y-shift z w)-t*(-3*curvature z) by ring]
  exact e.trans (mul_le_mul_of_nonneg_left move (zero_le_one.trans H.one))

theorem expansion (ap : 0 ≤ A) (up : 0 < u) (small : u ≤ 1)
    (sub : closedBall z (spanK L A*u) ⊆ closedBall p r)
    (tip : |w| ≤ 2*u) (time : t ∈ Icc (0:ℝ) (2*u^2)) (move : Move z y w t u A) :
    |Phi y - Phi z - a z * (w + k z*(w^2-6*t))| ≤ rowK L A * u^3 := by
  have lp := zero_lt_one.trans_le H.one
  have mp : 0 < markK L A := by unfold markK;positivity
  have sp : 0 < spanK L A := by unfold spanK;positivity
  have hz : z ∈ closedBall p r := sub (mem_closedBall_self (by positivity))
  have base : 2*u ≤ spanK L A*u := by
    unfold spanK
    nlinarith
  have seg (v : ℝ) (hv : v ∈ uIcc (0:ℝ) w) : shift z v ∈ closedBall z (spanK L A*u) := by
    rw [mem_closedBall,shift_distance]
    have h : |v| ≤ |w| := by simpa using abs_sub_left_of_mem_uIcc hv
    exact h.trans (tip.trans base)
  have bm := H.mark_bound ap up small hz time move
  have hy : y ∈ closedBall z (spanK L A*u) := by
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (shift z w) _).trans
    rw [shift_norm]
    unfold spanK
    linarith only [bm,tip,mul_le_mul_of_nonneg_left (pow_le_of_le_one up.le small
      (by decide : (2:ℕ) ≠ 0)) mp.le]
  have first := (H.tip_error (fun v hv => sub (seg v hv))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) tip 3) lp.le)
  have marks := (H.mark_error sub (seg w right_mem_uIcc) hy).trans
    (mul_le_mul_of_nonneg_left bm (by positivity))
  have linear := H.directional_error hz move
  let e₁ := Phi (shift z w) - Phi z - a z*w - curvature z*w^2/2
  let e₂ := Phi y - Phi (shift z w) - fderiv ℝ Phi z (y-shift z w)
  let e₃ := fderiv ℝ Phi z (y-shift z w) + 3*curvature z*t
  have eq : Phi y - Phi z - a z * (w+k z*(w^2-6*t)) = e₁+e₂+e₃ := by
    unfold e₁ e₂ e₃ curvature
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) linear).trans ?_)
  apply (add_le_add (add_le_add first marks) le_rfl).trans
  unfold rowK
  exact le_of_eq (by ring)

end Patch

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
