import KiwiLean.R033.FourPriceRateCap
import KiwiLean.R033.SechBrownianQuarter
/-! Unconditional universal exponent strictly below the second moment in the
four-window marked configuration bound. No folklore value for the exact
sech persistence exponent is used. -/
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem subquadratic_four_config (L:PathLaw stationary):
  ∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:Fin 4→PathLaw (windowKernel a b))
    (S:Fin 4→Set ℝ), (∀i,(S i).Nonempty)→(∀i,∀x∈S i,a≤exp x ∧ exp x≤b)→
    ∀{ι:Type}(V:Finset ι)(D:ι→ℝ)(c:ι→Fin 4→ℝ)(flip:ι→Bool),(∀j,0≤D j)→
    (∀j i,physicalTerminal (flip j) i=true→∀x∈S i,x≤c j i)→
    ∀(k:Fin 4→ℝ→ℝ),(∀i,Continuous (k i))→(∀i,∀t∈S i,0≤k i t)→
    (Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S (fun i t=>k i t+sharpAdded V D c i t))≤
      (∏j∈V,C*(1+D j)^(13/8:ℝ))*(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S k):=by
  obtain ⟨b,hb,rate⟩:=sech_rate_bracket L
  exact four_price_of_rate_cap L ⟨b,hb.2,rate⟩
#print axioms subquadratic_four_config
end KiwiLean.R033
