import KiwiLean.R007.CountableAssociation
/-! Deleting the tests in a packet costs at most the reciprocal of its
unconditional support. The outside tests need not have nonnegative levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem delete_block_price {Ω ι τ:Type} [MeasurableSpace Ω] [Countable ι]
    {P:Measure Ω} [IsProbabilityMeasure P] {X:τ→Ω→ℝ} (hg:IsGaussianProcess X P)
    (hm:∀s,Measurable (X s)) (hc:∀s,(∫w,X s w ∂P)=0) (cv:∀s t,0≤cov[X s,X t;P])
    (t:ι→τ) (k:ι→ℝ) (mark:ι→Prop) {p:ℝ} (hp:0<p)
    (floor:p≤P.real {w|∀i:{i//mark i},X (t i) w≤k i}) :
    P.real {w|∀i:{i//¬mark i},X (t i) w≤k i} ≤
      (p⁻¹)*P.real {w|∀i,X (t i) w≤k i} := by
  let L:= {w|∀i:{i//¬mark i},X (t i) w≤k i}
  let R:= {w|∀i:{i//mark i},X (t i) w≤k i}
  have eq:L∩R={w|∀i,X (t i) w≤k i}:=by
    ext w;constructor
    · rintro ⟨h,g⟩ i;by_cases b:mark i
      · exact g ⟨i,b⟩
      · exact h ⟨i,b⟩
    · intro h;exact ⟨fun i=>h i,fun i=>h i⟩
  have B:=countable_association hg hm hc cv (fun i:{i//¬mark i}=>t i) (fun i:{i//mark i}=>t i)
    (fun i=>k i) (fun i=>k i)
  change P.real L*P.real R≤P.real (L∩R) at B
  rw [eq] at B
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left floor ENNReal.toReal_nonneg).trans B)
#print axioms delete_block_price
end KiwiLean.R007.Gaussian
