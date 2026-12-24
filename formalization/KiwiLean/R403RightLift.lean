import KiwiLean.R403CharacterLift
import KiwiLean.R403LineInputs
import KiwiLean.R403CommonNormalSpace

/-! # Single-character right lift at the ridge

The full two-plane invariant subspace equals the common fixed space
of the two normal lines. The isometric parametrization of β identifies
the spectral level cut with the corresponding character projection.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.RidgePacket

open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {f : E →L[ℝ] ℝ} {S : Slab E f.ker ι} {l : f.ker →L[ℝ] ℝ}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {M : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (q : RidgePacket a S l P M)

local notation "H" => Lp ℂ 2 μ

local notation "N" => RidgeChart.N f l

set_option maxHeartbeats 2100000 in
theorem right_lift [IsProbabilityMeasure μ] [SeparableSpace H]
    {α β : ℝ →L[ℝ] E}
    (hT : ∀ x, Continuous (fun y => a.koopman y x))
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    (hn : ∀ x y, inner ℝ (β x) (β y) = inner ℝ x y)
    (ha : ∀ t, α t ∈ range N) (hb : ∀ t, β t ∈ range N)
    (hs : ∀ g, ∃ s t, N g = α s + β t) : q.RightLift α β := by
  intro v hv D _ g Z hz hZ hm
  let : CompleteSpace (normalSpace a (β : ℝ → E) (β g)) :=
    (normalSpace_isClosed a (β : ℝ → E) (β g)).completeSpace_coe
  rw [a.normal_level_projection β hp ht hn g] at hz
  have he := a.normalSpace_eq_sum (α := (α : ℝ → E)) (β := (β : ℝ → E))
    (n := (N : RidgeChart.G f l → E)) ha hb hs
  intro A u hu
  exact lift_character_column (z := β g) hT he q.vac q.data hv D hz hZ hm hu

#print axioms right_lift
end KiwiLean.R403.RidgePacket
