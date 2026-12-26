import KiwiLean.R033.IIDLeadingEquivalent
import KiwiLean.R033.IIDRenewalEquivalent
import KiwiLean.R033.CenteredStationaryRatio
import KiwiLean.P4b.FBMExistence

/-! The literal no-real-root probability is asymptotic to a positive constant times stationary survival to the fourth power. No density and no assumption on the atom at zero are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem centered_stationary_even (F : FBM.{0} (1/2)) (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ => centeredBenchmark F (2*k) /
      stationaryPrice G k ^ 4) atTop (𝓝 c) := by
  let d := fun k : ℕ => 2*(k+2)
  have grow : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun k => show k ≤ d k by unfold d; omega) tendsto_id
  obtain ⟨c,cp,lim⟩ := centered_stationary_ratio F G grow (fun k => by unfold d; omega)
  exact ⟨c,cp,(tendsto_add_atTop_iff_nat 2).mp lim⟩

theorem centered_iid_survival {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))} / stationaryPrice G k ^ 4)
      atTop (𝓝 c) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨a,ap,la⟩ := iid_leading_equivalent X ind mx ν iid m0 m2 hg mom F
  obtain ⟨b,bp,lb⟩ := centered_stationary_even F G
  have ii (i) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(iid i).map_eq.trans (iid 0).map_eq.symm⟩
  have v : Var[X 0;μ] ≠ 0 := by
    rw [(iid 0).variance_eq,variance_eq_integral aemeasurable_id]
    change (∫ x, (x - ∫ y, y ∂ν)^2 ∂ν) ≠ 0
    simp [m0,m2]
  refine iid_avoid_equivalent ind mx ii v (p:=fun k => stationaryPrice G k ^ 4)
    (fun k => pow_pos (stationaryPrice_pos G k) _) ?_ (mul_pos ap bp) ?_
  · simpa only [div_pow,one_pow] using (stationaryPrice_ratio G).pow 4
  refine (la.mul lb).congr' ?_
  filter_upwards [lb.eventually_ne bp.ne'] with k hk
  have h : centeredBenchmark F (2*k) ≠ 0 := by
    intro e
    apply hk
    rw [e,zero_div]
  field_simp [h]

#print axioms centered_iid_survival
end KiwiLean.R033
