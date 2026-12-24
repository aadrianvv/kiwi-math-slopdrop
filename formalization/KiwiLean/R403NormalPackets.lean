import KiwiLean.R403InvariantPackets
import KiwiLean.R403NormalSupportSum

/-! A common dense family of translated bounded invariant packets for an
arbitrary normal subgroup. The family depends on the zero character, not on
the nonzero normal level whose phase will later be used. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

local notation "H" => Lp ℂ 2 μ

theorem normal_packet_data [SeparableSpace H]
    (a : Action E μ) (normal : I → E) (tangent : L →L[ℝ] E)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) :
    ∃ (_ : CompleteSpace (normalSpace a normal 0)),
      ∃ (v : normalSpace a normal 0),
        (∀ᵐ ω ∂μ, (v : H) ω = 1) ∧ Nonempty (PacketData a (normalSpace a normal 0) v tangent) := by
  let F := normalSpace a normal 0
  let cF : CompleteSpace F := (normalSpace_isClosed a normal 0).completeSpace_coe
  let : CompleteSpace F := cF
  have inv (f : H) : f ∈ F ↔ ∀ i, ∀ᵐ ω ∂μ, f (a.τ (normal i) ω) = f ω := by
    simpa [normalWeight] using (normalSpace_iff a normal 0 f)
  let x := Lp.const 2 μ (1 : ℂ)
  have hc : ∀ᵐ ω ∂μ, x ω = 1 := Lp.coeFn_const 2 μ _
  have hx : x ∈ F := by
    apply (inv x).mpr
    intro i
    filter_upwards [hc,(a.preserving (normal i)).quasiMeasurePreserving.ae_eq_comp hc] with ω ho hp
    change x (a.τ (normal i) ω) = 1 at hp
    exact hp.trans ho.symm
  let v : F := ⟨x,hx⟩
  exact ⟨cF,v,hc,a.packet_data_subgroup tangent hT normal inv v hc⟩

#print axioms normal_packet_data

end KiwiLean.R403.Transfer.Action
