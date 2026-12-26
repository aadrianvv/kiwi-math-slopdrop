import KiwiLean.R033.SecondNegativeEquivalent
import KiwiLean.R033.IIDTranslation
import KiwiLean.R033.IIDPositiveTransfer

/-! No-root probability at even nominal degree for nonzero mean and
unit variance, including coefficient laws with an atom at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem positive_iid_survival {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (mp : 0 < ∫ x, x ∂ν) (unit : Var[id;ν] = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))} / stationaryPrice G k ^ 2)
      atTop (𝓝 c) := by
  let m := ∫ x, x ∂ν
  let ρ := ν.map (fun x => m-x)
  have f : Measurable (fun x : ℝ => m-x) := by fun_prop
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff f.aemeasurable).mpr inferInstance
  obtain ⟨y0,y2,ym⟩ := translated_unit_law ν unit (by linarith : 0 ≤ γ) mom
  exact positive_iid_of_favorable X ind mx ν iid mp unit G
    (second_negative_equivalent G ρ y0 y2 hg ym mp)

theorem nonzero_iid_survival {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (mn : (∫ x, x ∂ν) ≠ 0) (unit : Var[id;ν] = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))} / stationaryPrice G k ^ 2)
      atTop (𝓝 c) := by
  rcases mn.lt_or_gt with neg|pos
  · let ρ := ν.map (fun x => -x)
    let Y := fun i ω => -X i ω
    have f : Measurable (fun x : ℝ => -x) := measurable_neg
    have law : HasLaw (fun x : ℝ => -x) ρ ν := ⟨f.aemeasurable,rfl⟩
    have : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff f.aemeasurable).mpr inferInstance
    have iy : iIndepFun Y μ := ind.comp (fun _ x => -x) (fun _ => f)
    have yi (i) : HasLaw (Y i) ρ μ := law.comp (iid i)
    have pos : 0 < ∫ x, x ∂ρ := by
      rw [←law.integral_eq,integral_neg]
      exact neg_pos.mpr neg
    have unit' : Var[id;ρ] = 1 := by rw [←law.variance_eq,variance_fun_neg]; exact unit
    have mom' : Integrable (momentLoad (fun x : ℝ => x) γ) ρ := by
      simpa only [zero_sub] using reflected_shift_moment ν (by linarith : 0 ≤ γ) mom 0
    obtain ⟨c,cp,lim⟩ := positive_iid_survival Y iy (fun i => (mx i).neg) ρ yi pos unit' hg mom' G
    refine ⟨c,cp,lim.congr fun k => ?_⟩
    simp only [Y,Avoid,kac_eval,neg_mul,Finset.sum_neg_distrib,neg_ne_zero]
  exact positive_iid_survival X ind mx ν iid pos unit hg mom G

#print axioms positive_iid_survival
#print axioms nonzero_iid_survival
end KiwiLean.R033
