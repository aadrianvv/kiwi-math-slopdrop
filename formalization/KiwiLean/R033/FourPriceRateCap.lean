import KiwiLean.R033.SharpFourConfig
/-! Unconditional universal exponent strictly below the second moment in the
four-window marked configuration bound. No folklore value for the exact
sech persistence exponent is used. -/
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
theorem four_price_of_rate_cap (L:PathLaw stationary)(cap:∃b:ℝ,b≤1/4 ∧ HasRate L.samples L.μ b):
  ∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:Fin 4→PathLaw (windowKernel a b))
    (S:Fin 4→Set ℝ), (∀i,(S i).Nonempty)→(∀i,∀x∈S i,a≤exp x ∧ exp x≤b)→
    ∀{ι:Type}(V:Finset ι)(D:ι→ℝ)(c:ι→Fin 4→ℝ)(flip:ι→Bool),(∀j,0≤D j)→
    (∀j i,physicalTerminal (flip j) i=true→∀x∈S i,x≤c j i)→
    ∀(k:Fin 4→ℝ→ℝ),(∀i,Continuous (k i))→(∀i,∀t∈S i,0≤k i t)→
    (Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S (fun i t=>k i t+sharpAdded V D c i t))≤
      (∏j∈V,C*(1+D j)^(13/8:ℝ))*(Measure.pi (fun i=>(Q i).μ)).real (fourEvents Q S k):=by
  obtain ⟨β,_,hβ,J⟩:=sharp_four_config L
  obtain ⟨b,hb,rate⟩:=cap
  have E:β=b:=tendsto_nhds_unique hβ.2 rate.2
  obtain ⟨C,c0,S⟩:=J (1/48) (by norm_num)
  refine ⟨C,c0,?_⟩
  intro a b0 aq cap Q T ne bands ι V D c flip d0 term k ck hk
  apply (S aq cap Q T ne bands V D c flip d0 term k ck hk).trans
  apply mul_le_mul_of_nonneg_right _ (measureReal_nonneg)
  apply Finset.prod_le_prod₀
  · intro j _;exact mul_nonneg c0.le (rpow_nonneg (by linarith only [d0 j]) _)
  · intro j _
    apply mul_le_mul_of_nonneg_left _ c0.le
    apply rpow_le_rpow_of_exponent_le (by linarith only [d0 j])
    linarith only [hb,E]
#print axioms four_price_of_rate_cap
end KiwiLean.R033
