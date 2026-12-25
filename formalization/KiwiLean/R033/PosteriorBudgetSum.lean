import KiwiLean.R033.ConditionalRightBudget
import KiwiLean.R033.PhysicalBudgetDefinition
import KiwiLean.R033.RightBudgetClock
/-! Average actual row bounds geometrically over the window; the event
itself and its very small probability are arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem aggregate_posterior_budgets (F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    {γ B:ℝ}(hg:0<γ)(b0:0<B)
    (I:∀i,Integrable (fun z:DyadicWorld F=>physicalMark F (2^i) (z i)) W):
    ∃C:ℝ,0<C ∧ (∀h:ℕ,Integrable (normalizedRightBudget F h) W) ∧
       Tendsto (fun n:ℕ=>C/(((prefixCover (2*(n/4))-1:ℕ):ℝ)+1)^(γ/2)) atTop (𝓝 0) ∧
       ∀(h:ℕ)(A:Set (DyadicWorld F)),
       (∀j:Fin (prefixCover h),((∫z in A,physicalMark F (2^j.val) (z j.val) ∂W)/W.real A)^2≤
               B/((j.val:ℝ)+1)^γ)→((∫z in A,normalizedRightBudget F h z ∂W)/W.real A)≤
               C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2):=by
  let f:=fun (i:ℕ)(v:DyadicWorld F)=>physicalMark F (2^i) (v i)
  obtain ⟨K,kp,U⟩:=conditional_weighted_budget hg.le
  let C:=1+sqrt B*K
  have s0:0≤sqrt B*K:=mul_nonneg (sqrt_nonneg B) kp
  refine ⟨C,by dsimp only [C];linarith only [s0],?_,right_budget_clock (show 0<γ/2 by linarith) C,?_⟩
  · intro h
    apply integrable_finsetSum
    intro i _;exact (I i).const_mul _
  intro h A price
  have P:=U W A f I b0.le (prefixCover_size h) (fun i hi=>price ⟨i,hi⟩)
  exact P.trans (div_le_div_of_nonneg_right (by dsimp only [C];linarith) (rpow_nonneg (by positivity) _))
#print axioms aggregate_posterior_budgets
end KiwiLean.R033
