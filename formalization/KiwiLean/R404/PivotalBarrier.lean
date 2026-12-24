import KiwiLean.R404.PivotalTurn

/-! # A strict perturbation of the four-arm angular weight

At the maximally steep corner the square root of the weight pays
for the constant term near a collision. In the interior a multiple
of the original weight suffices. The resulting drift has a fixed
sign and is bounded away from zero at all distinct marked points. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real KiwiLean.R398.Arm.Transform.Stop.Cardy

theorem mass_sq (z : Triple) : mass (1/2) z ^ 2 = mass 1 z := by
  rw [mass,sq,← exp_add,mass]
  congr 1
  ring

theorem mass_le_one {z : Triple} (h : Apart z) {p : ℝ} (pos : 0 ≤ p) :
    mass p z ≤ 1 := by
  have up {x : ℝ} (xp : 0 < chord x) : logChord x ≤ 0 := log_nonpos xp.le (sin_le_one _)
  apply exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pos _)
  unfold logMass
  linarith only [up h.left,up h.middle,up h.right,up h.first,up h.last,up h.outer]

theorem weight_gradient_gap {z : Triple} (h : Apart z) (m : maximal z) :
    10 ≤ k z^2 * mass (1/2) z ∨ 1/1000000 ≤ mass 1 z := by
  by_cases small : mass (1/2) z ≤ 1/1000
  · left
    have le := weight_gradient h m
    rw [← mass_sq] at le
    have q := mul_le_mul_of_nonneg_left small
      (mul_nonneg (sq_nonneg (k z)) (mass_pos (1/2) z).le)
    have r := pow_le_pow_left₀ (mass_pos (1/2) z).le small 2
    linarith only [le,q,r]
  right
  rw [← mass_sq]
  exact (by norm_num : (1:ℝ)/1000000 ≤ (1/1000)^2).trans
    (pow_le_pow_left₀ (by norm_num) (le_of_not_ge small) 2)

def drift (α p : ℝ) (z : Triple) :=
  α*mass p z + (3*secondTip p z + transport p z)

def factor (δ : ℝ) := 10000000/δ

def correction (δ : ℝ) (z : Triple) :=
  1 + mass (1/2) z - factor δ * mass 1 z

def correctionDrift (δ : ℝ) (z : Triple) :=
  (5/4+δ) + drift (5/4+δ) (1/2) z - factor δ * drift (5/4+δ) 1 z

theorem strict_drift {δ : ℝ} (dp : 0 < δ) (le : δ ≤ 1)
    {z : Triple} (h : Apart z) (m : maximal z) : correctionDrift δ z ≤ -1 := by
  have id : drift (5/4+δ) 1 z = δ*mass 1 z := by
    rw [drift,generator h]
    ring
  rw [correctionDrift,id,factor,← mul_assoc,div_mul_cancel₀ _ dp.ne',drift,generator h]
  have ub := mass_le_one h (by norm_num : (0:ℝ) ≤ 1/2)
  have bd := mul_le_mul_of_nonneg_left ub dp.le
  rcases weight_gradient_gap h m with near|far
  · linarith only [mass_pos 1 z,ub,bd,le,near]
  linarith only [mul_nonneg (sq_nonneg (k z)) (mass_pos (1/2) z).le,ub,bd,le,far]

theorem fair_drift {z : Triple} (h : Apart z) : drift (5/4) 1 z = 0 := by
  rw [drift,eigenvalue h]
  ring

theorem weight_drift {δ : ℝ} (dp : 0 < δ) (le : δ ≤ 1) {z : Triple}
    (h : Apart z) (m : maximal z) {u : ℝ} (up : 0 ≤ u) :
    drift (5/4) 1 z + u*correctionDrift δ z ≤ -u ∧
    u ≤ drift (5/4) 1 z - u*correctionDrift δ z := by
  rw [fair_drift h]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (strict_drift dp le h m) up]

theorem upper_floor {δ u : ℝ} (dp : 0 < δ) (up : 0 ≤ u) (small : u * factor δ ≤ 1)
    (z : Triple) : u ≤ mass 1 z + u * correction δ z := by
  have fp : 0 < factor δ := div_pos (by norm_num) dp
  unfold correction
  linarith only [mul_le_mul_of_nonneg_right small (mass_pos 1 z).le,
    mul_nonneg up (mass_pos (1/2) z).le]

theorem lower_collision {δ u : ℝ} (up : 0 ≤ u) (small : u * factor δ ≤ 1)
    {z : Triple} (bad : 2*mass 1 z ≤ u) : mass 1 z - u * correction δ z ≤ 0 := by
  unfold correction
  linarith only [mul_le_mul_of_nonneg_right small (mass_pos 1 z).le,bad,
    mul_nonneg up (mass_pos (1/2) z).le]

theorem lower_interior {δ u : ℝ} (dp : 0 < δ) (up : 0 ≤ u)
    {z : Triple} (h : Apart z) (good : 4*u ≤ mass 1 z) :
    mass 1 z / 2 ≤ mass 1 z - u * correction δ z := by
  have fp : 0 < factor δ := div_pos (by norm_num) dp
  unfold correction
  linarith only [good,mul_le_mul_of_nonneg_left (mass_le_one h
    (by norm_num : (0:ℝ) ≤ 1/2)) up,mul_nonneg up (mul_pos fp (mass_pos 1 z)).le]

#print axioms weight_drift
#print axioms upper_floor
#print axioms lower_collision
#print axioms lower_interior
end KiwiLean.R404.Triangular.PivotalAngle
