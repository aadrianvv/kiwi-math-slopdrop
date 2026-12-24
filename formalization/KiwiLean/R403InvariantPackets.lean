import KiwiLean.R403InvariantMultipliers
import KiwiLean.R403InvariantIntertwining
import KiwiLean.R403PacketData

/-! Translated invariant packets and their lifted multiplier operators. -/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace Invariant

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X} 
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)}
local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint


set_option maxHeartbeats 2600000 in
/-- The vectors indexed by i are bounded in the underlying probability
variable, with bounds allowed to depend on i. Translation of a vector
by t x gives the full and restricted multiplier fields simultaneously. -/
theorem packet_data_subgroup [SeparableSpace F] [CompleteSpace F]
    (a : Action E μ) (t : L →L[ℝ] E)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) {I : Type*} (normal : I → E)
    (levels : ∀ g : H, g ∈ F ↔ ∀ h : I, ∀ᵐ ω ∂μ, g (a.τ (normal h) ω) = g ω)
    (v : F) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) : Nonempty (PacketData a F v t) := by
  obtain ⟨d,hd,hb⟩ := samples levels
  let b := fun i x => moved levels (t x) (d i)
  let c := fun i x => moved levels (t x) (conjugate levels (d i))
  have b0 (i : ℕ) : b i 0 = d i := by
    unfold b
    rw [map_zero, moved_zero]
  have hdc : DenseRange (fun i => conjugate levels (d i)) :=
    (conjugate_surj levels).denseRange.comp hd (continuous_conjugate levels)
  choose M Z m R hZ hR hm he using fun i => lifts levels t hT (d i) (hb i)
  choose N W n S hW hS hn hf using fun i => lifts levels t hT (conjugate levels (d i))
    (conjugate_bounded levels _ (hb i))
  have hi (i x) (f g : H) : ⟪M i x f, g⟫ = ⟪f, N i x g⟫ :=
    multiplier_inner (hm i x) (hn i x) (conjugate_moved levels (t x) (d i)) f g
  have hW' (i) : adj (Z i) = W i := adjoint_acts (hZ i) (hW i) (hi i)
  have hS' (i) : adj (R i) = S i := by
    apply adjoint_acts (hR i) (hS i)
    intro x f g
    change ⟪(m i x f : H), (g : H)⟫ = ⟪(f : H), (n i x g : H)⟫
    rw [he, hf, hi]
  refine ⟨⟨b, c, fun i => (continuous_move levels hT _).comp t.continuous,
    fun i => (continuous_move levels hT _).comp t.continuous, ?_, ?_, ?_,
    R, ?_, ?_, Z, M, hZ, hm, ?_, ?_, ?_⟩⟩
  · simp_rw [b0]
    exact hd
  · intro x
    exact (moved_surj levels (t x)).denseRange.comp hdc (continuous_moved levels (t x))
  · intro i x
    unfold c
    rw [b0, norm_moved, norm_conjugate]
  · intro i
    refine fun φ => packet_mul (b := b i) (hR i) ?_ v hv φ
    intro x f
    rw [he]
    exact hm i x f
  · intro i
    rw [ContinuousLinearMap.star_eq_adjoint, hS']
    refine fun φ => packet_mul (b := c i) (hS i) ?_ v hv φ
    intro x f
    rw [hf]
    exact hn i x f
  · intro i x
    rw [b0]
    rfl
  · intro J hJ i f
    exact lifted_inclusion (hZ i) (hR i) (he i) J hJ f
  · intro u U hu V hV i g
    exact lifted_phase_adjoint (hW i) (hS i) (hf i) (hn i) (hW' i) (hS' i)
      u U hu V hV g

/-- Compatibility wrapper for the normal line in R403 Part I. -/
theorem packet_data [SeparableSpace F] [CompleteSpace F]
    (a : Action E μ) (t : L →L[ℝ] E)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) (η : E)
    (levels : ∀ g : H, g ∈ F ↔ ∀ h : ℝ, ∀ᵐ ω ∂μ, g (a.τ (h • η) ω) = g ω)
    (v : F) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1) : Nonempty (PacketData a F v t) :=
  packet_data_subgroup a t hT (fun h : ℝ => h • η) levels v hv

#print axioms packet_data_subgroup

end KiwiLean.R403.Transfer.Action
