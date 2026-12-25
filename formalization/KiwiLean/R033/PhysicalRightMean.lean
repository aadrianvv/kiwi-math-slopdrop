import KiwiLean.R033.PhysicalBudgetDefinition
import KiwiLean.R033.PhysicalBudgetEstimate
import KiwiLean.R033.OrdinaryPhysicalKac
import KiwiLean.R033.PrefixCutGeometry
/-! Width-normalized approximation of the true iid stream has no logarithmic
loss. One all-degree coupling is fixed; changing the degree does not alter
the coefficient stream or the pair of physical Brownian paths on each cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem true_right_budget_expected (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)) ∧
       (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       (∀i,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)) ∧
       (∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i)) ∧
       ∀h:ℕ,Integrable (normalizedRightBudget F h) W ∧
       (∫v,normalizedRightBudget F h v ∂W)≤C/(((prefixCover h-1:ℕ):ℝ)+1)^(γ/2):=by
  obtain ⟨A,a,W,wp,_bl,raw,allord,law,J,g⟩:=raw_physical_Kac_family F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  obtain ⟨C,c,T⟩:=physical_budget_from_moments F W a hg J
  exact ⟨C,c,W,wp,raw,allord,law,g,T⟩
#print axioms true_right_budget_expected
end KiwiLean.R033
