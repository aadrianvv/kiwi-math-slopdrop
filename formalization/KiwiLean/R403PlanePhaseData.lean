import KiwiLean.R403HullSpectrum
import KiwiLean.R403TranslationPlane
import KiwiLean.R403StationaryKernel
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Initial invariant subspace and phase of the dynamical plane data,
for arbitrary real supporting functionals. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

structure PlanePhaseData (a : Action E μ) (P : Set E → H →L[ℂ] H)
    (f : E →L[ℝ] ℝ) (b : ℝ) where
  F : Submodule ℂ H
  complete : CompleteSpace F
  incl : F →L[ℂ] H
  incl_eq : incl = F.subtypeL
  U : F →L[ℂ] H
  v : F
  v_eq : ∀ᵐ ω ∂μ, (v : H) ω = 1
  unit : ‖v‖ = 1
  isometry : ∀ x, ‖incl x‖ = ‖x‖
  atom : P {0} (incl v) = incl v
  invariant : incl ∘L adj incl = P {θ | f θ = 0}
  phase : U ∘L adj U = P {θ | f θ = b}
  u : X → ℂ
  u_meas : Measurable u
  u_norm : ∀ x, ‖u x‖ ≤ 1
  U_apply : ∀ g, ∀ᵐ x ∂μ, U g x = u x * (incl g : H) x
  eta : E
  eta_dual : ∀ θ, inner ℝ θ eta = f θ
  levels : ∀ g : H, g ∈ F ↔ ∀ h : ℝ, ∀ᵐ x ∂μ, g (a.τ (h • eta) x) = g x

theorem plane_phase_data [SeparableSpace H]
    (a : Action E μ) {P : Set E → H →L[ℂ] H}
    (spectral : Spectral P) (self : ∀ A, MeasurableSet A → IsStarProjection (P A))
    (moments : HasMoments P a.koopman) (f : E →L[ℝ] ℝ) (b : ℝ) :
    Nonempty (PlanePhaseData a P f b) := by
  let η := (InnerProductSpace.toDual ℝ E).symm f
  have hf (θ : E) : inner ℝ θ η = f θ := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  let F := (P {θ | inner ℝ θ η = 0}).range
  have e0 : {θ | inner ℝ θ η = 0} = {θ | f θ = 0} := by simp only [hf]
  have eb : {θ | inner ℝ θ η = b} = {θ | f θ = b} := by simp only [hf]
  have h0 : MeasurableSet {θ | inner ℝ θ η = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
  have star0 := self _ h0
  obtain ⟨fi,fp⟩ := isStarProjection_iff_eq_starProjection_range.mp star0
  let : F.HasOrthogonalProjection := fi
  let j := F.subtypeL
  obtain ⟨completeF,u,U,um,un,_,uacts,Uproj⟩ := NormalPhase.phase_of_action a spectral
    (fun A hA => (self A hA).isSelfAdjoint) moments η b
  let : CompleteSpace F := completeF
  have fixed (g : H) : g ∈ F ↔ P {θ | inner ℝ θ η = 0} g = g := by
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg (fun A : H →L[ℂ] H => A x) (spectral.idempotent h0)
    · intro hg
      exact ⟨g,hg⟩
  have inv (g : H) : g ∈ F ↔ ∀ h : ℝ, ∀ᵐ x ∂μ, g (a.τ (h • η) x) = g x := by
    rw [fixed, NormalPhase.fixed_level_iff_eigen spectral
      (fun A hA => (self A hA).isSelfAdjoint) moments a.koopman_zero_eq a.norm_koopman]
    simp only [NormalPhase.normalCharacter,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_smul]
    constructor
    · intro hg h
      filter_upwards [a.coe_koopman (h • η) g] with x hx
      rw [hg h] at hx
      exact hx.symm
    · intro hg h
      apply Lp.ext
      filter_upwards [a.coe_koopman (h • η) g, hg h] with x hx he
      exact hx.trans he
  let x := Lp.const 2 μ (1 : ℂ)
  have xconst : ∀ᵐ ω ∂μ, x ω = 1 := Lp.coeFn_const 2 μ _
  have xunit : ‖x‖ = 1 := by
    simp [x,Lp.norm_const _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  have xfixed (y : E) : a.koopman y x = x := by
    apply Lp.ext
    filter_upwards [a.coe_koopman y x, xconst, (a.preserving y).quasiMeasurePreserving.ae xconst]
      with ω h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  let v : F := ⟨x, (fixed x).mpr (by
    apply (NormalPhase.fixed_level_iff_eigen spectral
      (fun A hA => (self A hA).isSelfAdjoint) moments a.koopman_zero_eq a.norm_koopman η 0 x).mpr
    intro h
    simpa [NormalPhase.normalCharacter] using xfixed (h • η))⟩
  have hatom : P {0} x = x := atom_of_invariant moments
    (self _ (measurableSet_singleton 0)) x xunit xfixed
  have incl_proj : j ∘L adj j = P {θ | inner ℝ θ η = 0} := by
    rw [fp]
    change F.subtypeL ∘L adj F.subtypeL = F.starProjection
    rw [F.adjoint_subtypeL]
    rfl
  refine ⟨⟨F,completeF,j,rfl,U,v,xconst,xunit,fun _ => rfl,hatom,?_,?_,u,um,un,uacts,η,hf,inv⟩⟩
  · simpa only [e0] using incl_proj
  · simpa only [eb] using Uproj

#print axioms plane_phase_data

end KiwiLean.R403.Transfer.Action
