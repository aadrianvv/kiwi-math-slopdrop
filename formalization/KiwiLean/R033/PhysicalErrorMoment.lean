import KiwiLean.R033.PhysicalOrderDefs
import KiwiLean.R033.ThreeSquareIntegral
/-! Unconditional error price on the *same* coupled space that carries the
target polynomial. The true two Brownian signs may be correlated with the raw
coefficients. In particular no conditional independence is used here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_error_moment (F:FBM (1/2)) {n:ℕ}(hn:0<n)(R:ℝ)(r0:0<R)
    (Q:Measure (SignBlock F n))(ws:MeasurePreserving Prod.fst Q (F.μ.prod F.μ))
    (I:Integrable (fun z=>physicalMark F n z^2) Q):
    Integrable (fun z=>physicalErrorMark F n R z^2) Q ∧
    (∫z,physicalErrorMark F n R z^2 ∂Q)≤3*(∫z,physicalMark F n z^2 ∂Q)+
       6*((2*(n:ℝ))/R)*(∫w,‖F.block 1 w‖^2 ∂F.μ):=by
  let q:=2*(n:ℝ)
  let d:=physicalMark F n
  let a:=fun z:SignBlock F n=>blockHeight F q z.1.1
  let b:=fun z:SignBlock F n=>blockHeight F q z.1.2
  let k:=sqrt (q/R)
  have qp:0<q:=by dsimp only [q];positivity
  have K:k^2=q/R:=Real.sq_sqrt (div_nonneg qp.le r0.le)
  have U:MeasurePreserving (fun z:SignBlock F n=>z.1.1) Q F.μ:=measurePreserving_fst.comp ws
  have V:MeasurePreserving (fun z:SignBlock F n=>z.1.2) Q F.μ:=measurePreserving_snd.comp ws
  obtain ⟨H,E⟩:=blockHeight_moment F qp 2
  have m:Measurable (fun w=>blockHeight F q w^2):=(blockHeight_meas F q).pow_const _
  have Ia:Integrable (fun z=>a z^2) Q:=U.hasLaw.integrable_comp H
  have Ib:Integrable (fun z=>b z^2) Q:=V.hasLaw.integrable_comp H
  have ea:(∫z,a z^2 ∂Q)=∫w,‖F.block 1 w‖^2 ∂F.μ:=(U.hasLaw.integral_comp m.aestronglyMeasurable).trans E
  have eb:(∫z,b z^2 ∂Q)=∫w,‖F.block 1 w‖^2 ∂F.μ:=(V.hasLaw.integral_comp m.aestronglyMeasurable).trans E
  have ma:Measurable a:=(blockHeight_meas F q).comp U.measurable
  have mb:Measurable b:=(blockHeight_meas F q).comp V.measurable
  obtain ⟨ie,cap⟩:=three_square_integral Q d a b (physicalMark_meas F n) ma mb I Ia Ib k
  refine ⟨ie,cap.trans_eq ?_⟩
  rw [K,ea,eb]
  dsimp only [q,d];ring
#print axioms physical_error_moment
end KiwiLean.R033
