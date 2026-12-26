import KiwiLean.R033.SignedTerminalDecay

/-! The first unit row reads both orientations of one Brownian primitive.
Unlike the cumulative history, this row starts at distance one half from
the end, which yields an extra uniform exponential factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem fresh_signed_side (F : FBM.{0} (1/2)) (z : F.Ω) (s : Bool) (w : ℝ) :
    signedSide s (freshSigned F z) w =
      unitRightRead F (by norm_num : (1:ℝ)/2 ≤ 1) 2 (s,w) z := by
  cases s
  · exact (firstUnit_read F z).2 w
  let a : ℝ := 1/2
  have lt : a < 1 := by norm_num [a]
  change exp (-w*2) * freshSigned F z (-w) = _
  rw [(firstUnit_read F z).2]
  unfold unitRightRead
  rw [smoothBrown_physical F lt,smoothBrown_physical F lt]
  let V := fun y => F.B (y-a) z
  let f := rightWeight false (-w) 1 2
  have E (y : ℝ) : rightWeight true w 1 2 y = exp (-w*2) * f y := by
    simp [f,rightWeight,rightSlope,rightOffset,exp_add]
  have S : rightSlope true w 1 = rightSlope false (-w) 1 := by simp [rightSlope]
  have I : (∫ y in a..1, rightSlope true w 1 * rightWeight true w 1 2 y * V y) =
      exp (-w*2) * ∫ y in a..1, rightSlope false (-w) 1 * f y * V y := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [E,S]
    ring
  change exp (-w*2) * (f 1 * V 1 - ∫ y in a..1, rightSlope false (-w) 1 * f y * V y) =
    rightWeight true w 1 2 1 * V 1 -
      (∫ y in a..1, rightSlope true w 1 * rightWeight true w 1 2 y * V y)
  rw [E,I]
  ring

theorem fresh_signed_decay (F : FBM.{0} (1/2)) (z : F.Ω) (s : Bool) {w : ℝ} (wp : 0 ≤ w) :
    (1+w) * signedSide s (freshSigned F z) w ≤
      blockHeight F (1-1/2) z * (1+w)^2 * exp (-(1/2)*w) := by
  let a : ℝ := 1/2
  have lt : a < 1 := by norm_num [a]
  let V := fun y => F.B (y-a) z
  let D := blockHeight F (1-a) z
  have E (y : ℝ) (hy : y ∈ Icc a 1) : |V y| ≤ D := by
    have H := (F.block (1-a) z).norm_coe_le_norm (rescale (1-a) (y-a))
    rw [F.block_rescale (sub_pos.mpr lt) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a),
      Real.norm_eq_abs] at H
    apply H.trans
    unfold D
    rw [blockHeight,le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr lt))]
    exact mul_le_of_le_one_right (norm_nonneg _) ((Real.sqrt_le_one).2 (by norm_num [a]))
  let B := exp (-(1/2)*w)
  have f (y : ℝ) (hy : y ∈ Icc a 1) : |rightWeight s w 1 2 y| ≤ B := by
    rw [rightWeight,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    cases s <;> simp only [rightOffset,rightSlope,Bool.false_eq_true,ite_false,ite_true,zero_add,div_one]
    · nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ y from hy.1) wp]
    · nlinarith only [mul_le_mul_of_nonneg_left hy.2 wp,wp]
  have gs : |rightSlope s w 1| = w := by cases s <;> simp [rightSlope,abs_of_nonneg wp]
  have C : Continuous (fun y => rightSlope s w 1 * rightWeight s w 1 2 y) := by
    unfold rightWeight; fun_prop
  have h := physical_endpoint_gap (ι:=Fin 0) lt.le (fun _ => 0) (fun _ => 0)
    (fun i => Fin.elim0 i) V ((F.paths z).comp (continuous_id.sub continuous_const))
    C (rightWeight_deriv s w 1 2) (M:=D)
    (fun y hy => by simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,abs_neg] using E y hy)
    (f 1 ⟨lt.le,le_rfl⟩) (L:=w*B) (fun y hy => by
      rw [abs_mul,gs]; exact mul_le_mul_of_nonneg_left (f y hy) wp)
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_sub,abs_neg] at h
  have read : signedSide s (freshSigned F z) w =
      endpointIntegral a 1 (rightWeight s w 1 2) (fun y => rightSlope s w 1 * rightWeight s w 1 2 y) V :=
    (fresh_signed_side F z s w).trans (smoothBrown_physical F lt _ z)
  rw [read]
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity : 0 ≤ 1+w)).trans
  change (1+w)*((B+w*B*(1-1/2))*D) ≤ D*(1+w)^2*B
  have dp : 0 ≤ D := blockHeight_nonneg F _ _
  have bp : 0 < B := exp_pos _
  linarith only [show 0 ≤ w*B*D*(1+w) by positivity]

#print axioms fresh_signed_side
#print axioms fresh_signed_decay
end KiwiLean.R033
