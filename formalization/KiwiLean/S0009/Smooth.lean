import KiwiLean.S0009.GaussianAtom
import KiwiLean.S0009.TraceEstimate

/-! Uniform first-passage point probabilities on a positive
fraction of the crossing length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

def smoothConstant := 4096*exp 768
lemma smoothConstant_pos : 0 < smoothConstant := by unfold smoothConstant;positivity

lemma through_atom {n : ℕ} (p : 0 < n) (h : ℕ) :
    (V.through h).real (duration n) = (h:ℝ)/n * V.drift.endpoint n h := by
  have E : (V.through h).real (duration n) = V.drift.passage n h := by
    rw [through,measureReal_def,Measure.restrict_apply (word_meas _),inter_comm];rfl
  rw [E,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  exact V.drift.ballot n h

lemma passage_decay {n h : ℕ} {y : ℝ} (p : 0 < n) (yp : 4 ≤ y)
    (l : y^2/8 ≤ h*V.speed) :
    (h:ℝ)/n * (exp (-(((h:ℝ)-n*V.speed)^2/(4*n)))*(exp 768/√n)) ≤
      smoothConstant*V.speed^2/y := by
  have Y : 0 < y := by linarith
  have N : 0 < √n := by positivity
  have E := V.speed_pos
  have B : (h:ℝ)/√n*(√n*V.speed) = h*V.speed := by field_simp
  have F : ((h:ℝ)/√n-√n*V.speed)^2/4 = ((h:ℝ)-n*V.speed)^2/(4*n) := by
    have G : (h:ℝ)/√n-√n*V.speed = ((h:ℝ)-n*V.speed)/√n := by
      rw [eq_div_iff N.ne',sub_mul,div_mul_cancel₀ _ N.ne',mul_right_comm,
        mul_self_sqrt (by positivity)]
    rw [G,div_pow,sq_sqrt (by positivity)]
    ring
  have H := atom_decay (show 0 ≤ (h:ℝ)/√n by positivity)
    (show 0 ≤ √n*V.speed by positivity) yp (by rwa [B])
  rw [F,mul_pow,sq_sqrt (by positivity)] at H
  unfold smoothConstant
  have K := mul_le_mul_of_nonneg_right H (exp_pos 768).le
  field_simp at K ⊢
  linarith

theorem smooth {h : ℕ} {y : ℝ} (p : 512 ≤ y) (q : V.speed ≤ 1/2)
    (l : y^2/8 ≤ h*V.speed) : V.Smooth h (smoothConstant*V.speed^2/y) := by
  intro n
  have S := V.speed_pos
  have Y : 0 < y := by linarith
  have P := smoothConstant_pos
  rcases le_or_gt h n with e|e
  · have H : 128^2 ≤ (n:ℝ) := by
      have F : (h:ℝ) ≤ n := by exact_mod_cast e
      nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have K : 128 ≤ √n := (Real.le_sqrt (by norm_num) (by positivity)).mpr H
    have N : 0 < n := by exact_mod_cast (show 0 < (n:ℝ) by linarith)
    rw [V.through_atom N]
    exact (mul_le_mul_of_nonneg_left (V.gaussian_atom K q e)
      (by positivity : 0 ≤ (h:ℝ)/n)).trans (V.passage_decay N (by linarith) l)
  have D : duration n ∩ pass h = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨a,b⟩
    have G := (tip_bounds w).2
    rw [b.1,show w.length=n from a] at G
    omega
  rw [through,measureReal_def,Measure.restrict_apply (word_meas _),D,measure_empty,
    ENNReal.toReal_zero]
  positivity

end Tilt
end KiwiLean.S0009
