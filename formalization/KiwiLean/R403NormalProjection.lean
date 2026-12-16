import KiwiLean.R403NormalSpectrum
import KiwiLean.R403PhaseOperator

/-! A realized Koopman representation supplies the invariant and normal-level
subspaces for the phase multiplier. Their orthogonal projections are the
actual spectral cuts, not extra assumptions. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate

namespace KiwiLean.R403.NormalPhase

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] {μ : Measure X}

local notation "H" => Lp ℂ 2 μ

theorem phase_of_koopman_spectral_levels
    {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (spectral : Spectral P) (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (moments : HasMoments P T) (t0 : T 0 = ContinuousLinearMap.id ℂ H)
    (iso : ∀ y x, ‖T y x‖ = ‖x‖) (η : E) (freq : ℝ)
    (τ : ℝ → X → X) (mp : ∀ h, QuasiMeasurePreserving (τ h) μ μ)
    (realizes : ∀ h f, ∀ᵐ x ∂μ, T (h • η) f x = f (τ h x))
    [SeparableSpace ((P {θ | inner ℝ θ η = freq}).range)] :
    ∃ (_ : CompleteSpace (P {θ | inner ℝ θ η = 0}).range),
    ∃ (u : X → ℂ) (U : (P {θ | inner ℝ θ η = 0}).range →L[ℂ] H),
      Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
      (∀ h, ∀ᵐ x ∂μ, u (τ h x) = normalCharacter freq h * u x) ∧
      (∀ f, ∀ᵐ x ∂μ, U f x = u x * (f : H) x) ∧
      U ∘L U.adjoint = P {θ | inner ℝ θ η = freq} := by
  let L (a : ℝ) : Set E := {θ | inner ℝ θ η = a}
  have Lm (a : ℝ) : MeasurableSet (L a) := measurableSet_eq_fun (by fun_prop) measurable_const
  have proj (a : ℝ) : IsStarProjection (P (L a)) :=
    ⟨spectral.idempotent (Lm a), self _ (Lm a)⟩
  let F := (P (L 0)).range
  let S := (P (L freq)).range
  obtain ⟨fi, fproj⟩ := isStarProjection_iff_eq_starProjection_range.mp (proj 0)
  obtain ⟨si, sproj⟩ := isStarProjection_iff_eq_starProjection_range.mp (proj freq)
  let : F.HasOrthogonalProjection := fi
  let : S.HasOrthogonalProjection := si
  have mem (a : ℝ) (f : H) : f ∈ (P (L a)).range ↔ P (L a) f = f := by
    constructor
    · rintro ⟨x, rfl⟩
      exact congrArg (fun A : H →L[ℂ] H => A x) (spectral.idempotent (Lm a))
    · intro hf
      exact ⟨f, hf⟩
  have closedF : IsClosed (F : Set H) := by
    have e : (F : Set H) = {f | P (L 0) f = f} := Set.ext (mem 0)
    rw [e]
    exact isClosed_eq (P (L 0)).continuous continuous_id
  let completeF : CompleteSpace F := closedF.completeSpace_coe
  let : CompleteSpace F := completeF
  have equiv (a : ℝ) (f : H) : f ∈ (P (L a)).range ↔
      ∀ h : ℝ, ∀ᵐ x ∂μ, f (τ h x) = normalCharacter a h * f x := by
    rw [mem, fixed_level_iff_eigen spectral self moments t0 iso η]
    constructor
    · intro hh h
      filter_upwards [realizes h f, Lp.coeFn_smul (normalCharacter a h) f] with x hx hs
      rw [hh h] at hx
      exact hx.symm.trans hs
    · intro hh h
      apply Lp.ext
      filter_upwards [realizes h f,hh h,Lp.coeFn_smul (normalCharacter a h) f] with x hx he hs
      exact hx.trans (he.trans hs.symm)
  obtain ⟨u,U,mu',bu,au,hu,pu⟩ := phase_multiplier_projection F S τ
    (normalCharacter freq) mp (normalCharacter_norm freq)
    (fun f => by change f ∈ (P (L 0)).range ↔ _; simpa only [normalCharacter,mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] using equiv 0 f) (equiv freq)
  exact ⟨completeF,u,U,mu',bu,au,hu,pu.trans sproj.symm⟩

#print axioms phase_of_koopman_spectral_levels

end KiwiLean.R403.NormalPhase
