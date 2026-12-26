import KiwiLean.R033.SignedLaplaceFresh
import KiwiLean.R033.ReversePhysicalBlock

/-! A common negative cap beyond the top of a forward prefix.
Rescaling to unit frequency keeps its probability bounded away
from zero on the whole half-line, uniformly in the prefix length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

def forwardCap (s C t : ℝ) := -C * sqrt (2*exp (s-t))

def PathLaw.forwardUnit {a b : ℝ} (bp : 0 < b) (Q : PathLaw (windowKernel a b)) :
    PathLaw (windowKernel (a/b) 1) where
  Ω := Q.Ω
  μ := Q.μ
  X := fun t => Q.X (t+log b)
  meas := fun _ => Q.meas _
  cont := fun w => (Q.cont w).comp (continuous_id.add continuous_const)
  gaussian := Q.gaussian.comp_right (fun t => t+log b)
  mean := fun _ => Q.mean _
  covar := by
    intro t u
    rw [Q.covar,translated_windowKernel,exp_neg,exp_log bp,mul_inv_cancel₀ bp.ne',div_eq_mul_inv]

theorem forward_cap_floor (F : FBM.{0} (1/2)) (L : ℝ) {C : ℝ} (cn : 0 ≤ C) :
    ∃ p : ℝ, 0 < p ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b → ∀ Q : PathLaw (windowKernel a b),
      ∀ {ι : Type} [Countable ι] (t : ι → ℝ), (∀ i, log b - L ≤ t i) →
      p ≤ Q.μ.real {w | ∀ i, Q.X (t i) w ≤ forwardCap (log b) C (t i)} := by
  obtain ⟨p,pp,_,floor⟩ := unit_right_floor F (exp_pos L).le cn
  refine ⟨p,pp,?_⟩
  intro a b ap wide Q ι _ t near
  have ab : a < b := by linarith
  have bp := ap.trans ab
  have low := div_pos ap bp
  have half : a/b ≤ 1/2 := (div_le_div_iff₀ bp (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  have short : a/b < 1 := half.trans_lt (by norm_num)
  let T := Q.forwardUnit bp
  let G := brownianWindow F low short
  let u := fun i => t i - log b
  let E := {z : C(ℝ,ℝ) | ∀ i, z (u i) ≤ forwardCap (log b) C (t i)}
  have me : MeasurableSet E := by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (ContinuousMap.measurable_eval (u i)) measurable_const
  have same : Q.μ.real {w | ∀ i, Q.X (t i) w ≤ forwardCap (log b) C (t i)} =
      G.μ.real (G.path ⁻¹' E) := by
    have eq : {w | ∀ i, Q.X (t i) w ≤ forwardCap (log b) C (t i)} = T.path ⁻¹' E := by
      ext w
      simp only [T,E,Set.mem_preimage,Set.mem_ofPred_eq,PathLaw.path,ContinuousMap.coe_mk,u,
        PathLaw.forwardUnit,sub_add_cancel]
    change _ = _
    rw [eq]
    change T.μ.real _ = _
    unfold Measure.real
    rw [←Measure.map_apply T.path_meas me,T.path_law_unique G,Measure.map_apply G.path_meas me]
  rw [same]
  let v := fun i => (false,exp (-u i))
  have loc (i) : (v i).2 ∈ Icc 0 (exp L) :=
    ⟨(exp_pos _).le,exp_le_exp.mpr (by unfold u; linarith only [near i])⟩
  refine (floor low.le half (by norm_num : (1:ℝ) ≤ 2) (by norm_num) v loc).trans
    (measureReal_mono ?_ (measure_ne_top F.μ _))
  intro w hw i
  have read : G.path w (u i) = sqrt 2 * exp (-u i/2) * unitRightRead F short.le 2 (v i) w := by
    change brownianPulse F short.le (u i) w =
      _ * smoothBrown F short.le (rightLoad false (exp (-u i)) 1 2) w
    rw [brownianPulse_physical F short,smoothBrown_physical F short]
    simpa only [log_one,add_zero,sqrt_one,div_one] using!
      primitiveOutput_terminal one_pos (a/b) 1 (u i) 2 (fun y => F.B (y-a/b) w)
  rw [read,forwardCap,Real.sqrt_mul (by norm_num),←exp_half,
    show log b-t i = -u i by unfold u; ring]
  exact (mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ sqrt 2*exp (-u i/2))).trans_eq
    (mul_comm ..)

#print axioms forward_cap_floor
end KiwiLean.R033
