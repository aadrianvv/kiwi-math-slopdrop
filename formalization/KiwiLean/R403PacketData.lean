import KiwiLean.R403Koopman
import KiwiLean.R403BandSpace
import KiwiLean.R403GlobalExchange

/-! Translated invariant packets, including both the full and restricted multipliers. -/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} (a : Action E μ)
local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

variable {F : Submodule ℂ H}

variable [NormedSpace ℝ E] {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

set_option maxHeartbeats 1600000 in
structure PacketData (a : Action E μ) (F : Submodule ℂ H) [CompleteSpace F]
    (v : F) (t : L →L[ℝ] E) where
  b : ℕ → L → F
  b' : ℕ → L → F
  continuous_b : ∀ i, Continuous (b i)
  continuous_b' : ∀ i, Continuous (b' i)
  dense_b : DenseRange (fun i ↦ b i 0)
  dense_b' : ∀ x, DenseRange (fun i ↦ b' i x)
  lengths : ∀ i x, ‖b' i x‖ = ‖b i 0‖
  R : ℕ → EndSec L F
  acts : ∀ i (φ : 𝓢(L, ℂ)), ∀ᵐ x, R i (packet φ v) x = φ x • b i x
  adjoint_acts : ∀ i (ψ : 𝓢(L, ℂ)), ∀ᵐ x, star (R i) (packet ψ v) x = ψ x • b' i x
  Z : ℕ → EndSec L H
  M : ℕ → L → H →L[ℂ] H
  lift : ∀ i, Acts (Z i) (M i)
  mul : ∀ i x f, ∀ᵐ ω ∂μ, M i x f ω = (b i x : H) ω * f ω
  translation : ∀ i x, (b i x : H) = a.koopman (t x) (b i 0 : H)
  inclusion : ∀ J : Sections L F →L[ℂ] Sections L H, Acts J (fun _ ↦ F.subtypeL) →
    ∀ i (f : Sections L F), J (R i f) = Z i (J f)
  phase_adjoint : ∀ (u : X → ℂ) (U : F →L[ℂ] H),
    (∀ f, ∀ᵐ ω ∂μ, U f ω = u ω * (f : H) ω) →
    ∀ V : Sections L F →L[ℂ] Sections L H, Acts V (fun _ ↦ U) →
      ∀ i (g : Sections L H), adj V (Z i g) = R i (adj V g)

end KiwiLean.R403.Transfer.Action
