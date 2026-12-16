import KiwiLean.R403InvariantContraction
import KiwiLean.R403InvariantMultipliers

/-! The projected coefficient gives actual lifted multiplication operators
both on the ambient section space and on the common invariant section space. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace Topology
noncomputable section

namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X I L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E)
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]

local notation "H" => Lp ℂ 2 μ

theorem projected_multiplier_lifts (l : L →L[ℝ] E)
    (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (b : H) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ C) :
    let F := normalSpace a t 0
    ∃ (M : L → H →L[ℂ] H) (Z : EndSec L H) (m : L → F →L[ℂ] F) (R : EndSec L F),
      Acts Z M ∧ Acts R m ∧
        (∀ x g, ∀ᵐ ω ∂μ, M x g ω = (F.starProjection (a.koopman (l x) b) : H) ω * g ω) ∧
        ∀ x (g : F), (m x g : H) = M x g := by
  let F := normalSpace a t 0
  have levels : ∀ g : H, g ∈ F ↔ ∀ i, ∀ᵐ ω ∂μ, g (a.τ (t i) ω) = g ω := by
    intro g
    simp [F,normalSpace_iff,normalWeight]
  let u : F := ⟨F.starProjection b, Submodule.starProjection_apply_mem _ _⟩
  have hu : ∀ᵐ ω ∂μ, ‖(u : H) ω‖ ≤ C := invariants_projection_bound a t b hC hb
  obtain ⟨M,Z,m,R,hZ,hR,hM,he⟩ := Invariant.lifts levels l hT u ⟨C,hu⟩
  refine ⟨M,Z,m,R,hZ,hR,?_ ,he⟩
  intro x g
  have commute := congrArg (fun A : H →L[ℂ] H ↦ A b) (invariants_commute_koopman a t (l x)).eq
  change a.koopman (l x) (F.starProjection b) = F.starProjection (a.koopman (l x) b) at commute
  filter_upwards [hM x g] with ω hw
  change M x g ω = (a.koopman (l x) (F.starProjection b) : H) ω * g ω at hw
  simpa only [commute] using hw

#print axioms projected_multiplier_lifts

end KiwiLean.R403.Transfer.Action
