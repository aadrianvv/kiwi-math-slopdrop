import KiwiLean.P4a.IsonormalLaw
/-! Product law of entire observable families: the middle sheet (including
its two exports) and the two private orthogonal residual sheets.
No restriction to finitely many observations and no independent-copies premise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def sheetRead {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} (J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → E) (w : Ω) (i : ι) : ℝ := J (u i) w

theorem three_sheet_law {Ω E I L R : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (m : I → E) (l : L → E) (r : R → E)
    (ml : ∀ i j, ⟪m i,l j⟫=0) (mr : ∀ i j, ⟪m i,r j⟫=0) (lr : ∀ i j, ⟪l i,r j⟫=0) :
    P.map (fun w => (sheetRead J m w,sheetRead J l w,sheetRead J r w)) =
       (P.map (sheetRead J m)).prod ((P.map (sheetRead J l)).prod (P.map (sheetRead J r))) := by
  let : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let split := fun y : (L ⊕ R) → ℝ => ((fun i => y (.inl i)),fun j => y (.inr j))
  have hs : Measurable split := (Measurable.of_eval (fun _ => measurable_pi_apply _)).prodMk
      (Measurable.of_eval (fun _ => measurable_pi_apply _))
  have d := eval_indep law m (Sum.elim l r) (fun i j => by cases j with
    | inl j => exact ml i j
    | inr j => exact mr i j)
  have f : IndepFun (sheetRead J m) (fun w => (sheetRead J l w,sheetRead J r w)) P :=
    d.comp measurable_id hs
  have g : IndepFun (sheetRead J l) (sheetRead J r) P := eval_indep law l r lr
  have meas {ι : Type} (x : ι → E) : Measurable (sheetRead J x) :=
    Measurable.of_eval (fun i => eval_meas J (x i))
  have k := f.map_prod_eq_prod_map_map (meas m).aemeasurable ((meas l).prodMk (meas r)).aemeasurable
  rw [g.map_prod_eq_prod_map_map (meas l).aemeasurable (meas r).aemeasurable] at k
  exact k
#print axioms three_sheet_law
end KiwiLean.R007.Gaussian
