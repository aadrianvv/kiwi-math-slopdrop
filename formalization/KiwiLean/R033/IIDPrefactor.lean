import KiwiLean.R033.StationaryClock
import KiwiLean.R033.IIDNonzeroSurvival

/-! Both ranked equivalents follow from the same one-dimensional stationary persistence asymptotic. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem SechPrefactor.transfer {G : PathLaw stationary} {β : ℝ} (pref : SechPrefactor G β)
    {p : ℕ → ℝ} (m : ℕ) {c : ℝ} (cp : 0 < c)
    (lim : Tendsto (fun k : ℕ => p k / stationaryPrice G k ^ m) atTop (𝓝 c)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^(β*m) * p k) atTop (𝓝 b) := by
  obtain ⟨a,ap,tend⟩ := pref.even
  refine ⟨a^m*c,mul_pos (pow_pos ap _) cp,((tend.pow m).mul lim).congr ?_⟩
  intro k
  rw [Real.rpow_mul_natCast (by positivity),mul_pow,mul_assoc,
    mul_div_cancel₀ _ (pow_pos (stationaryPrice_pos G k) m).ne']

theorem kac_iid_prefactor_of_sech (G : PathLaw stationary) (pref : SechPrefactor G (3/16))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (unit : Var[id;ν] = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν) :
    let α : ℝ := if (∫ x, x ∂ν) = 0 then 3/4 else 3/8
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^α *
      μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))}) atTop (𝓝 b) := by
  intro α
  let p := fun k : ℕ => μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))}
  by_cases m0 : (∫ x, x ∂ν) = 0
  · have m2 : (∫ x, x^2 ∂ν) = 1 := by
      rw [variance_eq_integral aemeasurable_id] at unit
      change (∫ x, (x - ∫ y, y ∂ν)^2 ∂ν) = 1 at unit
      simpa only [m0,sub_zero] using unit
    obtain ⟨c,cp,lim⟩ := centered_iid_survival X ind mx ν iid m0 m2 hg mom G
    rw [show α = 3/16 * (↑(4:ℕ) : ℝ) by unfold α; rw [ite_eq_left m0]; norm_num]
    exact pref.transfer (p:=p) 4 cp lim
  obtain ⟨c,cp,lim⟩ := nonzero_iid_survival X ind mx ν iid m0 unit hg mom G
  rw [show α = 3/16 * (↑(2:ℕ) : ℝ) by unfold α; rw [ite_eq_right m0]; norm_num]
  exact pref.transfer (p:=p) 2 cp lim

#print axioms kac_iid_prefactor_of_sech
end KiwiLean.R033
