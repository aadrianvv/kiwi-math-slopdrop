import KiwiLean.R033.PhysicalTerminalFour

/-! Positive signed-frequency data are precisely the physical terminal
path with a deterministic change of clock and amplitude. Negative data
give the opposite orientation of the same original noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem primitiveOutput_terminal {R : ℝ} (rp : 0 < R) (q r t J : ℝ) (V : ℝ → ℝ) :
    primitiveOutput q r (t+log R) V =
      sqrt 2 * exp (-t/2) * (endpointIntegral q r (rightWeight false (exp (-t)) R J)
        (fun y => rightSlope false (exp (-t)) R * rightWeight false (exp (-t)) R J y) V /
          sqrt R) := by
  let f := rightWeight false (exp (-t)) R J
  have E : exp (-(t+log R)) = exp (-t) / R := by
    rw [show -(t+log R) = -t-log R by ring,exp_sub,exp_log rp]
  have P (y) : pulse (t+log R) y = sqrt 2 * (exp (-t/2)/sqrt R) * f y := by
    unfold pulse
    rw [E,show -(t+log R)/2 = -t/2 - log R/2 by ring,exp_sub,exp_half (log R),exp_log rp]
    simp [f,rightWeight,rightOffset,rightSlope]
  rw [primitiveOutput,E,endpointIntegral]
  simp only [P,mul_assoc (sqrt 2 * _),mul_assoc (rightSlope ..),
    intervalIntegral.integral_const_mul]
  simp only [rightSlope,Bool.false_eq_true,ite_false]
  unfold f
  ring

theorem physical_terminal_positive (F : FBM.{0} (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F)
    (t J : ℝ) :
    physicalTerminalPath F h 0 sg z t = sqrt 2 * exp (-t/2) *
      (rightReference F z h J sg false (exp (-t)) / sqrt ((h:ℝ)+2)) := by
  simp only [physicalTerminalPath,ContinuousMap.coe_mk,terminalShift,sub_zero,rightReference,
    ←Fin.sum_univ_eq_sum_range,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have E : actualStart i.val+2*((2^i.val:ℕ):ℝ) = 2*actualStart i.val := by
    simp only [actualStart,Nat.cast_pow,Nat.cast_ofNat]; ring
  have lt := dyadOld_lt h i
  unfold dyadOld dyadNew at lt
  rw [ordinaryRefPulse,E,clipBrownRead_lt F lt,brownianPulse_physical F lt]
  exact primitiveOutput_terminal (by positivity : 0 < (h:ℝ)+2) _ _ _ _ _

theorem right_reference_flip (F : FBM (1/2)) (h : ℕ) (sg : Bool) (z : DyadicWorld F)
    (w J : ℝ) :
    rightReference F z h J sg true w = exp (-(w / ((h:ℝ)+2))*J) *
      rightReference F z h 0 sg false (-w) := by
  let R : ℝ := (h:ℝ)+2
  have E (y : ℝ) : rightWeight true w R J y =
      exp (-(w/R)*J) * rightWeight false (-w) R 0 y := by
    simp [rightWeight,rightSlope,rightOffset,exp_add]; ring
  have S : rightSlope true w R = rightSlope false (-w) R := by simp [rightSlope]; ring
  unfold rightReference
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := actualStart i
  let b := min R (2*a)
  let V := fun y => F.B (y-a) (cutSign sg (z i).1)
  let f := rightWeight false (-w) R 0
  have I : (∫ y in a..b, rightSlope true w R * rightWeight true w R J y * V y) =
      exp (-(w/R)*J) * ∫ y in a..b, rightSlope false (-w) R * f y * V y := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [f]
    rw [E,S]
    ring
  change rightWeight true w R J b * V b -
      (∫ y in a..b, rightSlope true w R * rightWeight true w R J y * V y) =
    exp (-(w/R)*J) * (f b * V b - ∫ y in a..b, rightSlope false (-w) R * f y * V y)
  rw [E,I]
  unfold f
  ring

#print axioms physical_terminal_positive
#print axioms right_reference_flip
end KiwiLean.R033
