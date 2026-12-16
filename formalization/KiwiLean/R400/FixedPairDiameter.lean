import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exact antipodal radius at most the initial centered radius

If a and b are in the disk of radius M < 1, their pseudohyperbolic
distance is at most 2M/(1+M²). Equality forces them to be antipodal
and both on the circle. An intermediate-value argument gives a real
radius r ≤ M with this same distance between −r and r, without choosing
a square-root branch in a Möbius formula.
-/

namespace KiwiLean.R400.FixedPairDiameter

open Set Complex
open scoped ComplexConjugate

noncomputable section

def opposedDistance (r : ℝ) : ℝ := 2*r/(1+r^2)

/-- The difference of squared cross products splits into two
nonnegative slacks: ordinary diameter and the radial denominators. -/
private theorem distance_cross {A B D N M : ℝ}
    (a0 : 0 ≤ A) (b0 : 0 ≤ B) (d0 : 0 ≤ D) (n0 : 0 ≤ N)
    (am : A ≤ M) (bm : B ≤ M) (small : M < 1) (tri : D ≤ A + B)
    (shape : N^2 - D^2 = (1-B^2)*(1-A^2)) :
    D*(1+M^2) ≤ 2*M*N ∧ (D*(1+M^2) = 2*M*N → D = 2*M) := by
  have m0 := a0.trans am
  have m1 : 0 < 1-M^2 := by nlinarith
  have ax : 1-M^2 ≤ 1-A^2 := by nlinarith
  have bx : 1-M^2 ≤ 1-B^2 := by nlinarith
  have prod : (1-M^2)^2 ≤ (1-B^2)*(1-A^2) := by
    rw [sq]
    exact mul_le_mul bx ax m1.le (m1.le.trans bx)
  have limit : D ≤ 2*M := by linarith
  have s1 : (1-M^2)^2 * ((2*M)^2-D^2) ≥ 0 := mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((sq_le_sq₀ d0 (by positivity)).mpr limit))
  have s2 := mul_nonneg (sq_nonneg (2*M)) (sub_nonneg.mpr prod)
  have identity : (2*M*N)^2 - (D*(1+M^2))^2 =
      (1-M^2)^2 * ((2*M)^2-D^2) + (2*M)^2 * ((1-B^2)*(1-A^2) - (1-M^2)^2) := by
    rw [← shape]
    ring
  refine ⟨(sq_le_sq₀ (by positivity) (by positivity)).mp (by linarith only [identity, s1, s2]), ?_⟩
  intro eq
  by_contra ne
  have strict := mul_pos (sq_pos_of_pos m1)
    (sub_pos.mpr ((sq_lt_sq₀ d0 (by positivity)).mpr (lt_of_le_of_ne limit ne)))
  rw [eq, sub_self] at identity
  linarith only [identity, strict, s2]

theorem distance_bound {a b : ℂ} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (small : M < 1) :
    ‖(a-b)/(1-conj b*a)‖ ≤ opposedDistance M ∧
      (‖(a-b)/(1-conj b*a)‖ = opposedDistance M → b = -a ∧ ‖a‖ = M) := by
  have denom : 0 < ‖1-conj b*a‖ := by
    apply norm_pos_iff.mpr
    intro eq
    have e := congrArg norm (sub_eq_zero.mp eq)
    rw [norm_one, norm_mul, norm_conj] at e
    nlinarith [mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb),
      (norm_nonneg _).trans ha]
  have shape : ‖1-conj b*a‖^2 - ‖a-b‖^2 = (1-‖b‖^2)*(1-‖a‖^2) := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      conj_re, conj_im, one_re, one_im]
    ring
  obtain ⟨le, sharp⟩ := distance_cross (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    denom.le ha hb small (norm_sub_le a b) shape
  rw [norm_div, opposedDistance]
  refine ⟨(div_le_div_iff₀ denom (by positivity)).mpr le, fun eq => ?_⟩
  have diam := sharp ((div_eq_div_iff denom.ne' (by positivity)).mp eq)
  have aEq : ‖a‖ = M := by linarith [norm_sub_le a b]
  have bEq : ‖b‖ = M := by linarith [norm_sub_le a b]
  have sum := parallelogram_law_with_norm ℂ a b
  rw [diam, aEq, bEq] at sum
  have zero : a+b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [sum]))
  exact ⟨eq_neg_of_add_eq_zero_right zero, aEq⟩

/-- This particular radius comes with equality information about the
*original* marks, not only the locations in the new coordinates. -/
theorem exists_radius {a b : ℂ} {M : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (small : M < 1) (ne : a ≠ b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ M ∧ opposedDistance r = ‖(a-b)/(1-conj b*a)‖ ∧
      (r = M → b = -a ∧ ‖a‖ = M) := by
  have m0 := (norm_nonneg _).trans ha
  have denom : 1-conj b*a ≠ 0 := by
    intro eq
    have e := congrArg norm (sub_eq_zero.mp eq)
    rw [norm_one, norm_mul, norm_conj] at e
    nlinarith [mul_le_mul hb ha (norm_nonneg _) m0]
  have pos := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr ne) denom)
  obtain ⟨limit, sharp⟩ := distance_bound ha hb small
  have cont : Continuous opposedDistance := by
    unfold opposedDistance
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun x => by positivity)
  have z : opposedDistance 0 = 0 := by simp [opposedDistance]
  obtain ⟨r, hr, eq⟩ := intermediate_value_Icc m0 cont.continuousOn ⟨z.trans_le pos.le, limit⟩
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hr.2, eq, ?_⟩
  · intro h
    rw [← h, z] at eq
    exact pos.ne eq
  · intro h
    rw [h] at eq
    exact sharp eq.symm

end
end KiwiLean.R400.FixedPairDiameter
