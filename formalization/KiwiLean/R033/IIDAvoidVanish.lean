import KiwiLean.R033.CenteredNegativeVanish
import KiwiLean.R033.LeadingAvoidSplit
import KiwiLean.R033.ReflectedCentered

/-! Transfer the upper exponent through both signs, then allow
any number of vanishing leading coefficients by geometric renewal. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem iid_negative_vanish {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β)
    {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun k : ℕ => degreeWeight (4*β-ε) k *
      μ.real ((fun ω i => X i ω) ⁻¹' negativeDegree (2*k))) atTop (𝓝 0) := by
  refine (centered_negative_vanish ν (centered_memLp_two m2) m0 m2 hg mom G rate ep).congr ?_
  intro k
  let P := fun ω j => X j ω
  have law : MeasurePreserving (seqPrefix (2*k+1) ∘ P) μ (Measure.pi (fun _ : Fin (2*k+1) => ν)) := by
    refine ⟨Measurable.of_eval (fun j : Fin (2*k+1) => mx j.val),?_⟩
    exact ((ind.precomp (g:=fun j : Fin (2*k+1) => j.val) Fin.val_injective).hasLaw_pi
      (fun j : Fin (2*k+1) => iid j.val)).map_eq
  exact congrArg (degreeWeight (4*β-ε) k * ·) (negativeDegree_mass μ ν _ P law).symm

theorem iid_avoid_vanish {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) {β : ℝ} (rate : HasRate G.samples G.μ β)
    {ε : ℝ} (ep : 0 < ε) :
    Tendsto (fun k : ℕ => degreeWeight (4*β-ε) k *
      μ.real (avoidAt X (2*k+1))) atTop (𝓝 0) := by
  let Y := fun i ω => -X i ω
  let ρ := ν.map (fun x => -x)
  have neg : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have ref : HasLaw (fun x : ℝ => -x) ρ ν := ⟨neg.aemeasurable,rfl⟩
  let : IsProbabilityMeasure ρ := ⟨by unfold ρ; rw [Measure.map_apply neg MeasurableSet.univ]; simp⟩
  have law (i) : HasLaw (Y i) ρ μ := ref.comp (iid i)
  have iy : iIndepFun Y μ := ind.comp (fun _ x => -x) (fun _ => neg)
  obtain ⟨y0,y2,ym⟩ := reflected_centered ν m0 m2 mom
  have a := iid_negative_vanish X ind mx ν iid m0 m2 hg mom G rate ep
  have b := iid_negative_vanish Y iy (fun i => (mx i).neg) ρ law y0 y2 hg ym G rate ep
  have ii (i) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(iid i).map_eq.trans (iid 0).map_eq.symm⟩
  have v : Var[X 0;μ] ≠ 0 := by
    rw [(iid 0).variance_eq,variance_eq_integral aemeasurable_id]
    change (∫ x, (x - ∫ y, y ∂ν)^2 ∂ν) ≠ 0
    simp [m0,m2]
  have lead : Tendsto (fun k : ℕ => degreeWeight (4*β-ε) k *
      μ.real (leadingAvoid X k)) atTop (𝓝 0) := by
    have lim := a.add b
    rw [zero_add] at lim
    refine squeeze_zero (fun k => mul_nonneg (by unfold degreeWeight; positivity) measureReal_nonneg)
      ?_ lim
    intro k
    rw [leadingAvoid_split,←mul_add]
    exact mul_le_mul_of_nonneg_left (measureReal_union_le ..) (by unfold degreeWeight; positivity)
  simpa only [zero_div] using no_root_prefactor_from_leading ind mx ii v (4*β-ε) 0 lead

#print axioms iid_avoid_vanish
end KiwiLean.R033
