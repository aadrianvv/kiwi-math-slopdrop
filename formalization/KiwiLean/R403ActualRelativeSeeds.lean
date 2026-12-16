import KiwiLean.R403NormalPacketTrace
import KiwiLean.R403SpectralBands
import KiwiLean.R403NormalSupportSum
import KiwiLean.R403StationaryKernel

/-! R403 Part II: build the relative trace's full countable seed family from
the actual probability action, normal-invariant packets and spectral cuts. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X I L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

local notation "H" => Lp ℂ 2 μ

set_option maxHeartbeats 3200000 in
theorem PacketData.relative_seeds [SeparableSpace H]
    {a : Action E μ} (normal : I → E) {l : L →L[ℝ] E}
    {F : Submodule ℂ H} [CompleteSpace F] {v : F}
    (D : PacketData a F v ((2 * π) • l)) (vOne : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (inv : ∀ f : F, ∀ h : I, ∀ᵐ ω ∂μ, (f : H) (a.τ (normal h) ω) = (f : H) ω)
    (residual : ∀ y : E, ∃ h : I, y - l (l.adjoint y) = normal h)
    (hilb : ∀ x, ‖l x‖ = ‖x‖)
    {P : Set E → H →L[ℂ] H} (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (moments : HasMoments P a.koopman) :
    Nonempty (D.toTracePackets.system.Seeds) := by
  have invv (y : E) : a.koopman y (v : H) = v := by
    apply Lp.ext
    filter_upwards [a.coe_koopman y (v : H),vOne,
      (a.preserving y).quasiMeasurePreserving.ae_eq_comp vOne] with ω ho h₁ h₂
    change (v : H) (a.τ y ω) = 1 at h₂
    rw [ho,h₁,h₂]
  have vn : ‖(v : H)‖ = 1 := by
    have e : (v : H) = Lp.const 2 μ (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [vOne, Lp.coeFn_const 2 μ (1 : ℂ)] with ω h₁ h₂
      exact h₁.trans h₂.symm
    rw [e]
    simp [Lp.norm_const _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  have atom : P {0} (F.subtypeL D.toTracePackets.v) = F.subtypeL D.toTracePackets.v :=
    atom_of_invariant moments (hp _ (measurableSet_singleton 0)) v vn invv
  have lifts (y : E) : ∃ Z : EndSec L H, Acts Z (twistedTranslation l a.koopman y) := by
    apply Acts.lift (c := 1)
    · intro g
      have h : Continuous (fun x : L => Complex.exp (↑(inner ℝ (l x) y) * Complex.I)) := by fun_prop
      exact h.aestronglyMeasurable.smul
        ((a.koopman y).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    · refine Eventually.of_forall fun x f => ?_
      change ‖Complex.exp (↑(inner ℝ (l x) y) * Complex.I) • a.koopman y f‖ ≤ _
      simp [norm_smul,Complex.norm_exp,a.norm_koopman]
  choose Y hY using lifts
  have hC (i : ℕ) (y : E) : Commute (D.toTracePackets.X i) (Y y) ∧
      Commute (star (D.toTracePackets.X i)) (Y y) :=
    D.twist_translation_family normal inv y residual (hY y) i
  obtain ⟨bands⟩ := D.toTracePackets.spectral_bands hp moments hY hC hilb atom
  obtain ⟨multipliers⟩ := D.normal_multipliers vOne
  obtain ⟨J,hJ⟩ := Acts.const L F.subtypeL
  have jn : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hJ f] with s h
    rw [h,one_mul]
    rfl
  exact ⟨D.toTracePackets.seeds bands multipliers hJ jn (D.inclusion_intertwines hJ)⟩

#print axioms PacketData.relative_seeds

end KiwiLean.R403.Transfer.Action
