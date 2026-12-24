import KiwiLean.R403InvariantSamples

/-! # R403: conjugation and packet action on the invariant fibre

Conjugation commutes with the Koopman action. Pointwise adjoints
therefore lift to adjoints of multipliers on the section space.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action.Invariant

open Trace

variable {E X : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} {a : Action E μ} {I : Type*} {normal : I → E}
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)}
local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint


variable (levels : ∀ g : Lp ℂ 2 μ, g ∈ F ↔ ∀ h : I, ∀ᵐ ω ∂μ, g (a.τ (normal h) ω) = g ω)

lemma conjugate_moved (y : E) (f : F) :
    ∀ᵐ ω ∂μ, (moved levels y (conjugate levels f) : H) ω = conj ((moved levels y f : H) ω) := by
  filter_upwards [a.coe_koopman y (conjugate levels f), a.coe_koopman y f,
    (a.preserving y).quasiMeasurePreserving.ae (conjugate_ae levels f)] with ω h₁ h₂ h₃
  change a.koopman y (conjugate levels f : H) ω = conj (a.koopman y (f : H) ω)
  rw [h₁, h₂, h₃]

lemma conjugate_bounded (f : F) (hb : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖(f : H) ω‖ ≤ C) :
    ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖(conjugate levels f : H) ω‖ ≤ C := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C, ?_⟩
  filter_upwards [hC, conjugate_ae levels f] with ω hb' he
  rwa [he, Complex.norm_conj]

lemma adjoint_acts {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [CompleteSpace D] {M N : L → D →L[ℂ] D} {Z Z' : EndSec L D}
    (hZ : Acts Z M) (hZ' : Acts Z' N)
    (hi : ∀ x f g, ⟪M x f, g⟫ = ⟪f, N x g⟫) :
    adj Z = Z' := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hZ f, hZ' g] with x h₁ h₂
  rw [h₁, h₂, hi]

lemma multiplier_inner {M N : H →L[ℂ] H} {p q : H}
    (hM : ∀ g, ∀ᵐ ω ∂μ, M g ω = p ω * g ω)
    (hN : ∀ g, ∀ᵐ ω ∂μ, N g ω = q ω * g ω)
    (h : ∀ᵐ ω ∂μ, q ω = conj (p ω)) (f g : H) : ⟪M f, g⟫ = ⟪f, N g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM f, hN g, h] with ω hm hn he
  rw [hm, hn, he, RCLike.inner_apply', RCLike.inner_apply', map_mul]
  ring

lemma packet_mul {b : L → F} {m : L → F →L[ℂ] F} {R : EndSec L F}
    (hR : Acts R m) (hm : ∀ x (f : F), ∀ᵐ ω ∂μ, (m x f : H) ω = (b x : H) ω * (f : H) ω)
    (v : F) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) (φ : 𝓢(L, ℂ)) :
    ∀ᵐ x, R (packet φ v) x = φ x • b x := by
  filter_upwards [hR (packet φ v), packet_ae φ v] with x hr hp
  have he : m x v = b x := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hm x v, hv] with ω h₁ h₂
    rw [h₁, h₂, mul_one]
  rw [hr, hp, map_smul, he]

end KiwiLean.R403.Transfer.Action.Invariant
