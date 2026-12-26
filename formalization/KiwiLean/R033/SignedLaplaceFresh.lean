import KiwiLean.R033.SignedLaplaceSupport
import KiwiLean.R033.UnitRightFloor

/-! A fresh first row is a Brownian integral on the upper half of the
unit interval. Its canonical continuation recovers each direct read
without any approximation, including the zero frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def firstUnitWindow (F : FBM.{0} (1/2)) : PathLaw (windowKernel (1/2) 1) :=
  brownianWindow F (by norm_num) (by norm_num)

def freshSigned (F : FBM.{0} (1/2)) (w : F.Ω) :=
  laplaceDecode ((firstUnitWindow F).path w)

theorem firstUnit_preserving (F : FBM.{0} (1/2)) :
    MeasurePreserving (fun w : ReverseHead 1 => w 0) (reverseProposals F 0 1)
      (firstUnitWindow F).rowMeasure := by
  have E : (reverseBlock F 0 0).rowMeasure = (firstUnitWindow F).rowMeasure := by
    have low : exp (reverseClock 0 1) = 1/2 := by
      simp only [reverseClock,Nat.cast_one,one_mul,zero_sub,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
      ring
    have high : exp (reverseClock 0 0) = 1 := by simp [reverseClock]
    have eq : windowKernel (exp (reverseClock 0 1)) (exp (reverseClock 0 0)) =
        windowKernel (1/2) 1 := by rw [low,high]
    exact (show ∀ {K L : ℝ → ℝ → ℝ} (P : PathLaw K) (Q : PathLaw L), K = L →
        P.rowMeasure = Q.rowMeasure from by
          intro K L P Q h
          subst L
          exact P.path_law_unique Q) _ _ eq
  rw [←E]
  exact measurePreserving_eval (fun i : Fin 1 => (reverseBlock F 0 i.val).rowMeasure) 0

theorem firstUnit_read (F : FBM.{0} (1/2)) (w : F.Ω) :
    (firstUnitWindow F).path w ∈ laplaceDomain ∧
    ∀ x, freshSigned F w x = unitRightRead F (by norm_num : (1:ℝ)/2 ≤ 1) 2 (false,x) w := by
  let a : ℝ := 1/2
  have ap : 0 < a := by norm_num [a]
  have lt : a < 1 := by norm_num [a]
  let V := fun y => F.B (y-a) w
  have bound (y : ℝ) (hy : y ∈ Icc a 1) : |V y| ≤ ‖F.block (1-a) w‖ := by
    have H := (F.block (1-a) w).norm_coe_le_norm (rescale (1-a) (y-a))
    rw [F.block_rescale (sub_pos.mpr lt) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a),
      Real.norm_eq_abs] at H
    exact H
  obtain ⟨A,B,hA,hB,read⟩ := laplace_integral ap.le lt.le le_rfl one_pos
    ((F.paths w).comp (continuous_id.sub continuous_const)) bound 2
  have K : laplaceRead A B ∈ laplaceCompact ‖F.block (1-a) w‖ := ⟨A,B,hA,hB,rfl⟩
  have E : laplaceObserve (laplaceRead A B) = (firstUnitWindow F).path w := by
    ext t
    change sqrt 2 * exp (-t/2) * laplaceRead A B (exp (-t)) = brownianPulse F lt.le t w
    rw [brownianPulse_physical F lt,←read]
    simpa only [log_one,add_zero,sqrt_one,div_one] using!
      (primitiveOutput_terminal one_pos a 1 t 2 V).symm
  refine ⟨laplaceObserved_sub _ ⟨_,K,E⟩,?_⟩
  intro x
  rw [freshSigned,←E,laplaceDecode_observe (laplaceCompact_sub _ K),←read]
  exact (smoothBrown_physical F lt (rightLoad false x 1 2) w).symm

#print axioms firstUnit_read
end KiwiLean.R033
