import KiwiLean.R033.PhysicalBudgetDefinition
import KiwiLean.R033.RightMeanEnvelope
/-! Budget estimate before choosing any particular original coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem physical_budget_from_moments (F:FBM.{0} (1/2)) (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    {A γ:ℝ}(a:0<A)(hg:0<γ)
    (J:∀i,Integrable (fun w:DyadicWorld F=>(physicalMark F (2^i) (w i))^2) W ∧
      (∫w,(physicalMark F (2^i) (w i))^2 ∂W)≤A/((i:ℝ)+1)^γ):
    ∃C:ℝ,0<C ∧ ∀h:ℕ,Integrable (normalizedRightBudget F h) W ∧
       (∫v,normalizedRightBudget F h v ∂W)≤C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2):=by
  let D:=fun (i:ℕ)(v:DyadicWorld F)=>physicalMark F (2^i) (v i)
  have md(i:ℕ):Measurable (D i):=(physicalMark_meas F (2^i)).comp (measurable_pi_apply i)
  obtain ⟨B,b,M⟩:=right_mean_envelope hg.le
  let C:=1+sqrt A*B
  have K:0≤sqrt A*B:=mul_nonneg (sqrt_nonneg A) b
  refine ⟨C,by dsimp only [C];linarith only [K],?_⟩
  intro h;constructor
  · apply integrable_finsetSum
    intro i _
    have I:MemLp (D i) 2 W:=(memLp_two_iff_integrable_sq (md i).aestronglyMeasurable).2 (J i).1
    exact (I.integrable (by norm_num)).const_mul _
  · have m:=M W D md a.le (fun i=>(J i).1) (fun i=>(J i).2) (prefixCover_size h)
    apply m.trans
    exact div_le_div_of_nonneg_right (by dsimp only [C];linarith) (rpow_nonneg (by positivity) _)
#print axioms physical_budget_from_moments
end KiwiLean.R033
