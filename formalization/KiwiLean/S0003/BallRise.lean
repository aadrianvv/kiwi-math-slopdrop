import Mathlib.Analysis.Real.Sqrt

/-! Solving the equation of a ball along a ray. Here r is its
radius, b is the center norm, and p is the projection onto the ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Polar

def rise (r b p : ℝ) := p + sqrt (r^2-b^2+p^2) - r

variable {r b p q : ℝ}

lemma root_abs (a : 0 ≤ b) (h : b ≤ r) (p : ℝ) :
    |p| ≤ sqrt (r^2-b^2+p^2) := by
  apply Real.abs_le_sqrt
  linarith [pow_le_pow_left₀ a h 2]

lemma ray_iff (a : 0 ≤ b) (h : b ≤ r) {t : ℝ} (k : 0 ≤ t) :
    t^2-2*t*p+b^2 ≤ r^2 ↔ t ≤ r+rise r b p := by
  have B : 0 ≤ r^2-b^2+p^2 := by
    linarith [pow_le_pow_left₀ a h 2,sq_nonneg p]
  have G := (le_abs_self p).trans (root_abs a h p)
  rw [show t^2-2*t*p+b^2 ≤ r^2 ↔ (t-p)^2 ≤ r^2-b^2+p^2 by
    constructor <;> intro H <;> linarith]
  rw [←sq_abs (t-p),←Real.le_sqrt (abs_nonneg _) B,abs_le,rise]
  constructor
  · intro H
    linarith
  intro H
  constructor <;> linarith

lemma rise_bounds (h : b ≤ r) (v : |p| ≤ b) (hr : 0 < r) :
    p-b^2/r ≤ rise r b p ∧ rise r b p ≤ p := by
  have a := (abs_nonneg p).trans v
  have B : 0 ≤ r^2-b^2+p^2 := by
    linarith [pow_le_pow_left₀ a h 2,sq_nonneg p]
  have E := Real.sq_sqrt B
  have G : sqrt (r^2-b^2+p^2) ≤ r := by
    rw [Real.sqrt_le_iff]
    exact ⟨hr.le,by linarith [pow_le_pow_left₀ (abs_nonneg _) v 2,sq_abs p]⟩
  unfold rise
  constructor
  · rw [sub_le_comm,le_div_iff₀ hr]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (r^2-b^2+p^2)) (sub_nonneg.mpr G),sq_nonneg p]
  linarith

lemma root_lip (a : 0 ≤ b) (h : b ≤ r) (p q : ℝ) :
    |sqrt (r^2-b^2+p^2)-sqrt (r^2-b^2+q^2)| ≤ |p-q| := by
  let X := sqrt (r^2-b^2+p^2)
  let Y := sqrt (r^2-b^2+q^2)
  have nx : 0 ≤ X := Real.sqrt_nonneg _
  have ny : 0 ≤ Y := Real.sqrt_nonneg _
  rcases (add_nonneg nx ny).eq_or_lt with e|e
  · have H : X = Y := by linarith
    change |X-Y| ≤ _
    rw [H,sub_self,abs_zero]
    exact abs_nonneg _
  have B := pow_le_pow_left₀ a h 2
  have xp : X^2 = r^2-b^2+p^2 := Real.sq_sqrt (by linarith [sq_nonneg p])
  have yq : Y^2 = r^2-b^2+q^2 := Real.sq_sqrt (by linarith [sq_nonneg q])
  apply le_of_mul_le_mul_right _ e
  change |X-Y| * (X+Y) ≤ _
  rw [←abs_of_pos e,←abs_mul,show (X-Y)*(X+Y) = (p-q)*(p+q) by linarith,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le p q).trans
    ((add_le_add (root_abs a h p) (root_abs a h q)).trans (le_abs_self _))) (abs_nonneg _)

lemma rise_lip (a : 0 ≤ b) (h : b ≤ r) (p q : ℝ) :
    |rise r b p-rise r b q| ≤ 2*|p-q| := by
  rw [rise,rise,sub_sub_sub_cancel_right,add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (root_lip a h p q))

end Polar
end KiwiLean.S0003
