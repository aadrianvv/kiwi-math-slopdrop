import KiwiLean.R007.CoupledReference
import KiwiLean.R007.FiniteSigns
/-! Simultaneous one-output and two-independent-output reference equivalents,
in the original nonnegative orientation. The exponents are θ and 2θ and the
leading constants C and C², not two unrelated exponential rates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem nonnegative_of_positive_grid {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (gridLim : ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ Tendsto (fun t => exp (θ*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C)) :
    ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0 < θ ∧ 0 < C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, t ∈ Icc 0 T → ⇑(J (interior T t)) =ᵐ[P] U T t) ∧
      let A := fun T => {w | ∀ t ∈ Icc 0 T, 0 ≤ U T t w}
      Tendsto (fun t => exp (θ*t)*P.real (A t)) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (2*θ*t)*(P.prod P).real (A t ×ˢ A t)) atTop (𝓝 (C^2)) := by
  obtain ⟨θ,C,hθ,hC,H⟩ := gridLim
  choose B U hm hc he ht hsplit using coupled_continuous_reference law
  refine ⟨θ,C,U,hθ,hC,fun T t => (hm T t).2,fun T w => (hc T w).2,ht,?_⟩
  let A := fun T => {w | ∀ t ∈ Icc 0 T, 0 ≤ U T t w}
  have lim : Tendsto (fun t => exp (θ*t)*P.real (A t)) atTop (𝓝 C) := by
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    apply congrArg (fun z : ℝ => exp (θ*T)*z)
    apply congrArg ENNReal.toReal
    have eq := sign_barriers law (fun q : ℚ => interior T (grid T q)) (fun _ => 0)
    simp only [neg_zero] at eq
    refine eq.symm.trans (measure_congr ?_)
    filter_upwards [ae_all_iff.mpr (fun q : ℚ => ht T (grid T q) (grid_mem hT q))] with w ew
    apply propext
    simpa only [A,Set.mem_ofPred_eq,ew,neg_nonpos] using
      grid_test hT (Y:=fun s => -U T s w) (hc T w).2.neg
  exact ⟨lim,independent_survival_pair A lim⟩
#print axioms nonnegative_of_positive_grid
end KiwiLean.R007.Gaussian
