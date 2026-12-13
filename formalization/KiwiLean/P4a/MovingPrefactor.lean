import KiwiLean.P4a.TiltLower
import KiwiLean.P4a.TiltPositive

/-! Strict positivity for moving boundaries from the lower bound in the
level-one problem. This bypasses all support questions for the early
nonstationary kernels and works without observing either endpoint. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Filter Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H C ε θ c L δ K : ℝ} {X : ℝ → Ω → ℝ}

theorem moving_prefactor_pos
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hθ : 0 ≤ θ) (hc : 0 < c)
    (hq : ∀ᶠ s in atTop, c ≤ exp (θ*s)*P.real {ω | ∀ t ∈ Icc 0 s, X t ω ≤ exp (-H*t)})
    (A : ℝ → Set Ω)
    (hA : ∀ᶠ s in atTop, ∀ᵐ ω ∂P,
      (∀ t ∈ Icc 0 s, X t ω ≤ -C*exp (-ε*t)) → ω ∈ A s)
    (hδ : 0 < δ) (hK : 0 < K)
    (he : ∀ᶠ s in atTop, |exp (θ*s)*P.real (A s) - L| ≤ K*exp (-δ*s)) : 0 < L := by
  refine positive_of_tilt (p := fun s ↦ P.real (A s))
    (q := fun s ↦ P.real {ω | ∀ t ∈ Icc 0 s, X t ω ≤ exp (-H*t)}) hθ hδ hK hc
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hq ?_ he
  intro r hr
  obtain ⟨B,hB,ht⟩ := moving_level_compare hJ h₀ h₁ hC hε hX hcont r hr
  exact ⟨B,hB,hA.mono fun s hs ↦ ht s (A s) hs⟩

theorem moving_observation_pos
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hθ : 0 ≤ θ) (hc : 0 < c)
    (hq : ∀ᶠ s in atTop, c ≤ exp (θ*s)*P.real {ω | ∀ t ∈ Icc 0 s, X t ω ≤ exp (-H*t)})
    (S : ℝ → Set ℝ) (b : ℝ → ℝ)
    (hS : ∀ᶠ s in atTop, S s ⊆ Icc 0 s)
    (hb : ∀ᶠ s in atTop, ∀ t ∈ S s, |b t| ≤ C*exp (-ε*t))
    (hδ : 0 < δ) (hK : 0 < K)
    (he : ∀ᶠ s in atTop,
      |exp (θ*s)*P.real {ω | ∀ t ∈ S s, X t ω ≤ b t} - L| ≤ K*exp (-δ*s)) : 0 < L := by
  refine moving_prefactor_pos hJ h₀ h₁ hC hε hX hcont hθ hc hq
    (fun s ↦ {ω | ∀ t ∈ S s, X t ω ≤ b t}) ?_ hδ hK he
  filter_upwards [hS,hb] with s hsub hbound
  exact ae_of_all _ fun ω h t ht ↦ (h t (hsub ht)).trans
    (by rw [neg_mul]; exact (abs_le.mp (hbound t ht)).1)

#print axioms moving_prefactor_pos
#print axioms moving_observation_pos
end
end KiwiLean.P4a
