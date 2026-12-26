import KiwiLean.R033.CenteredPowerLower

/-! Lower exponent on an arbitrary iid probability space, including
possible degree drops and coefficient distributions with atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem iid_centered_lower {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → (n:ℝ)^(-(4*β+ε)) ≤
      μ.real {ω | Avoid (kac (n+1) (fun j => X j ω))} := by
  filter_upwards [centered_power_lower ν H m0 m2 hg mom G rate ep] with n h
  intro even
  let P := fun ω j => X j ω
  have law : MeasurePreserving (seqPrefix (n+1) ∘ P) μ (Measure.pi (fun _ : Fin (n+1) => ν)) := by
    refine ⟨Measurable.of_eval (fun j : Fin (n+1) => mx j.val),?_⟩
    exact ((ind.precomp (g:=fun j : Fin (n+1) => j.val) Fin.val_injective).hasLaw_pi
      (fun j : Fin (n+1) => iid j.val)).map_eq
  apply (h even).trans
  rw [←negativeDegree_mass μ ν n P law]
  exact measureReal_mono (fun ω hω x => (hω.2 x).ne)

#print axioms iid_centered_lower
end KiwiLean.R033
