import KiwiLean.P4a.IsonormalLaw
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Probability.Process.FiniteDimensionalLaws
/-! Full equality of joint Gaussian field laws, for two different Hilbert
driving spaces and two different probability spaces. No countability or
nonsingularity is imposed on the family of observations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem joint_gram_law {Ω Ω' E E' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {P : Measure Ω} {Q : Measure Ω'} {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : E' →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (u : ι → E) (v : ι → E') (h : ∀ i j, ⟪u i,u j⟫=⟪v i,v j⟫) :
    IdentDistrib (fun w i => J (u i) w) (fun w i => J' (v i) w) P Q := by
  classical
  let : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let : IsProbabilityMeasure Q := (law' 0).hasGaussianLaw.isProbabilityMeasure
  let X := fun i w => J (u i) w
  let Y := fun i w => J' (v i) w
  have mx : Measurable (fun w i => X i w) := Measurable.of_eval fun i => eval_meas J _
  have my : Measurable (fun w i => Y i w) := Measurable.of_eval fun i => eval_meas J' _
  refine ⟨mx.aemeasurable,my.aemeasurable,?_⟩
  have HG (I : Finset ι) : P.map (fun w => I.restrict (X · w)) =
      Q.map (fun w => I.restrict (Y · w)) := by
    have H := Matrix.posSemidef_gram ℝ (fun i : I => v i)
    have H1 := eval_law law (fun i : I => u i) H (fun i j => h i j)
    have H2 := eval_law law' (fun i : I => v i) H (fun _ _ => rfl)
    exact H1.map_eq.trans H2.map_eq.symm
  have lim : IsProjectiveLimit (P.map (fun w => (X · w)))
      (fun I : Finset ι => Q.map (fun w => I.restrict (Y · w))) :=
    fun I => (isProjectiveLimit_map (X:=X) mx.aemeasurable I).trans (HG I)
  exact lim.unique (isProjectiveLimit_map (X:=Y) my.aemeasurable)
#print axioms joint_gram_law
end KiwiLean.R007.Gaussian
