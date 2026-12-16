import KiwiLean.R403NormalSupportSum
import KiwiLean.R403SignedJump

/-! # The trace arithmetic of a reflected pair of ridges

The four weights are masses of maximal phases for a single normal
action, at frequencies 0, g, h and g+h. The exchange comparison uses
only the finite differences of projections. No subtraction of infinite
traces, normalization by matrix size or positivity of a denominator
is assumed.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403

universe u

open Transfer Transfer.Action

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) {m₀ m₁ m₂ m₃ : ℝ}

/-- The output of (4), (11) and (13) for one orientation of a ridge.
The arguments are the four actual intrinsic masses; the two reflected
masses are not identified in this definition. -/
def PhaseJump (m₀ m₁ m₂ m₃ : ℝ) : Prop :=
  ∃ (J : Type u) (t : J → E) (g h : E)
    (U₀ : FullNormalPhase a t 0) (U₁ : FullNormalPhase a t g)
    (U₂ : FullNormalPhase a t h) (U₃ : FullNormalPhase a t (g+h)),
    m₀ * U₀.mass.toReal - m₁ * U₁.mass.toReal =
      m₂ * U₂.mass.toReal - m₃ * U₃.mass.toReal

namespace PhaseJump

variable {a}

theorem le [IsProbabilityMeasure μ] (jump : PhaseJump a m₀ m₁ m₁ m₀)
    (hn : 0 ≤ m₁) : m₀ ≤ m₁ := by
  obtain ⟨J,t,g,h,U₀,U₁,U₂,U₃,he⟩ := jump
  have hf {k : E} (U : FullNormalPhase a t k) : U.mass ≠ ∞ := measure_ne_top _ _
  have hs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hf U₃⟩)
    (FullNormalPhase.mass_add_le a t U₁ U₂ U₃)
  rw [ENNReal.toReal_add (hf U₁) (hf U₂),
    ENNReal.toReal_add ENNReal.one_ne_top (hf U₃),ENNReal.toReal_one] at hs
  rw [FullNormalPhase.mass_zero a t U₀,ENNReal.toReal_one,mul_one] at he
  have hp : 0 < 1+U₃.mass.toReal := add_pos_of_pos_of_nonneg one_pos ENNReal.toReal_nonneg
  apply le_of_mul_le_mul_right _ hp
  calc
    m₀ * (1+U₃.mass.toReal) = m₁ * (U₁.mass.toReal+U₂.mass.toReal) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hn

variable {R : Type*} [CStarAlgebra R] {I : TracedIdeal R}
    {J : Type u} {t : J → E} {g h : E}
    {M C A D C' A' D' R₀ R₁ R₂ R₃ : R}

/-- Obtaining the jump from two crossings: the assumptions are the
monomial compactness estimate, the finite signed projection differences,
and the four individual trace formulas for the normal bands. -/
theorem of_crossings (U₀ : FullNormalPhase a t 0) (U₁ : FullNormalPhase a t g)
    (U₂ : FullNormalPhase a t h) (U₃ : FullNormalPhase a t (g+h))
    (p : Crossing I M C A D) (q : Crossing I M C' A' D')
    (hAA : Commute A A') (hDD : Commute D D')
    (ht : ∀ n : ℕ, D * (M - (C + D)) ^ n * (C - C') ∈ I.comp)
    (ha : A-A' = R₀-R₁) (hd : D-D' = R₂-R₃)
    (h₀ : R₀ ∈ I.fin ∧ I.tr R₀ = m₀ * U₀.mass.toReal)
    (h₁ : R₁ ∈ I.fin ∧ I.tr R₁ = m₁ * U₁.mass.toReal)
    (h₂ : R₂ ∈ I.fin ∧ I.tr R₂ = m₂ * U₂.mass.toReal)
    (h₃ : R₃ ∈ I.fin ∧ I.tr R₃ = m₃ * U₃.mass.toReal) :
    PhaseJump a m₀ m₁ m₂ m₃ := by
  have hfa : A-A' ∈ I.fin := ha.symm ▸ I.fin.sub_mem h₀.1 h₁.1
  have hfd : D-D' ∈ I.fin := hd.symm ▸ I.fin.sub_mem h₂.1 h₃.1
  have he := p.signed_jump q hAA hDD hfa hfd ht
  rw [ha,hd,I.tr_sub h₀.1 h₁.1,I.tr_sub h₂.1 h₃.1,h₀.2,h₁.2,h₂.2,h₃.2] at he
  exact ⟨J,t,g,h,U₀,U₁,U₂,U₃,he⟩

end PhaseJump
end KiwiLean.R403
