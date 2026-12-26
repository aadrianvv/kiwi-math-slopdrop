import KiwiLean.R404.DriveGaussian

/-! Independent continuation for finitely many disjoint signals on one
configuration. Only the unused parts of their clocks are independent. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open ProbabilityTheory WithLp
open scoped RealInnerProductSpace
local notation "crit" => siteLaw critical

variable {ι : Type} [Fintype ι]

def jointly (X : ι → Config → ℝ × ℝ) (S : ι → ℝ)
    (p : Config × (ι → ℝ)) : EuclideanSpace ℝ ι :=
  toLp 2 fun i => completed (X i) (S i) (p.1,p.2 i)

omit [Fintype ι] in
theorem jointly_measurable {X : ι → Config → ℝ × ℝ}
    (m : ∀ i, Measurable (X i)) (S : ι → ℝ) : Measurable (jointly X S) := by
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  exact (completed_measurable (m i) _).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

def jointLaw (X : ι → Config → ℝ × ℝ) (m : ∀ i, Measurable (X i)) (S : ι → ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨((crit).prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map (jointly X S),
   (Measure.isProbabilityMeasure_map_iff (jointly_measurable m S).aemeasurable).mpr inferInstance⟩

theorem integrate_normal {X : ι → Config → ℝ × ℝ} {S : ι → ℝ}
    (ω : Config) (hi : ∀ i, (X i ω).2 ≤ S i) (t : EuclideanSpace ℝ ι) :
    (∫ z, Complex.exp (↑⟪jointly X S (ω,z),t⟫ * Complex.I)
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1)) =
    (∏ i, Complex.exp (-3*(t i:ℂ)^2*S i)) *
      ∏ i, factor (t i) (X i ω).1 (X i ω).2 := by
  let G := fun (i : ι) (x : ℝ) =>
    Complex.exp (↑(t i) * ↑(completed (X i) (S i) (ω,x)) * Complex.I)
  have e (z : ι → ℝ) :
      Complex.exp (↑⟪jointly X S (ω,z),t⟫ * Complex.I) = ∏ i, G i (z i) := by
    simp [PiLp.inner_apply,jointly,G,Finset.sum_mul,Complex.exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod G,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (inner (t i) (X i ω).1 _).trans (split_gaussian (hi i) (t i) (X i ω).1)

#print axioms integrate_normal

end
end KiwiLean.R404.Triangular.Drive
