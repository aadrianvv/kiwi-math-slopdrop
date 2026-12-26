import KiwiLean.R033.DoubleContact
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Compact two-window probabilities converge under weak convergence
of the conditioned window laws and a vanishing lower frequency edge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem double_boundary_null (G : PathLaw stationary) (P : ProbabilityMeasure C(ℝ,ℝ))
    (a : ℝ) {J : ℝ} (jp : 0 ≤ J) :
    ((diracProba a).prod (doubleLaw G P) : Measure (ℝ × DoubleState)) (frontier (doubleEvent J)) = 0 := by
  change (Measure.dirac a).prod (doubleLaw G P : Measure DoubleState) _ = 0
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left isClosed_frontier.measurableSet]
  let S := Prod.mk a ⁻¹' frontier (doubleEvent J)
  have ms : MeasurableSet S := measurable_prodMk_left isClosed_frontier.measurableSet
  change (P.prod P : Measure _).prod (joinPathLaw G : Measure _) S = 0
  rw [Measure.prod_apply ms]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro x
  change (joinPathLaw G : Measure C(ℝ,ℝ)) (Prod.mk x ⁻¹' S) = 0
  rw [← (joinPathLaw_preserving G).measure_preimage
    (measurable_prodMk_left ms).nullMeasurableSet]
  exact double_contact_slice G a jp x

theorem double_compact_limit (G : PathLaw stationary)
    {P : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {μ : ProbabilityMeasure C(ℝ,ℝ)}
    (weak : Tendsto P atTop (𝓝 μ)) {a : ℕ → ℝ} (lim : Tendsto a atTop (𝓝 0))
    {J : ℝ} (jp : 0 ≤ J) :
    Tendsto (fun n => (doubleLaw G (P n) : Measure DoubleState).real (doubleTest (a n) J))
      atTop (𝓝 ((doubleLaw G μ : Measure DoubleState).real (doubleTest 0 J))) := by
  let R (n) := (diracProba (a n)).prod (doubleLaw G (P n))
  let U := (diracProba (0:ℝ)).prod (doubleLaw G μ)
  have pairs : Tendsto (fun n => (P n).prod (P n)) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (weak.prodMk_nhds weak)
  have tw : Tendsto (fun n => doubleLaw G (P n)) atTop (𝓝 (doubleLaw G μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (pairs.prodMk_nhds tendsto_const_nhds)
  have weak' : Tendsto R atTop (𝓝 U) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (((continuous_diracProba.tendsto _).comp lim).prodMk_nhds tw)
  have test (q : ℝ) (ν : ProbabilityMeasure C(ℝ,ℝ)) :
      ((diracProba q).prod (doubleLaw G ν) : Measure (ℝ × DoubleState)) (doubleEvent J) =
        (doubleLaw G ν : Measure DoubleState) (doubleTest q J) := by
    change (Measure.dirac q).prod (doubleLaw G ν : Measure DoubleState) _ = _
    rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left (doubleEvent_closed J).measurableSet]
    rfl
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak'
    (double_boundary_null G μ 0 jp)
  simp only [R,U,test] at H
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp H

#print axioms double_boundary_null
#print axioms double_compact_limit
end KiwiLean.R033
