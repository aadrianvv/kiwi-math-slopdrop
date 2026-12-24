import KiwiLean.R403AdjointCompression
import KiwiLean.R403ProjectedMultiplier
import KiwiLean.R403AllColumns

/-!
# R403 Part II §4: common conditional coefficients for the two compressions

The projection of a bounded coefficient remains bounded and commutes
with the Koopman action. Consequently its lift is itself an admissible
twist, including when it is not one of the chosen countable samples.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace

variable {E X I I' I'' L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {α : I → E} {β : I' → E} {n : I'' → E} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "G" => normalSpace a α 0
local notation "F" => normalSpace a n 0

set_option maxHeartbeats 1300000 in
theorem TwistsBy.realize (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    {b : H} (hb : b ∈ G) {c : ℝ} (hc : 0 ≤ c) (hb' : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ c)
    {Z : EndSec L H} (hZ : TwistsBy a t b Z) :
    ∃ M : L → H →L[ℂ] H, Acts Z M ∧
      ∀ x g, ∀ᵐ ω ∂μ, M x g ω = a.koopman (t x) b ω * g ω := by
  obtain ⟨M,_,_,_,_,_,hM,_⟩ := a.projected_multiplier_lifts α t hT b hc hb'
  have hm (x : L) (g : H) : ∀ᵐ ω ∂μ, M x g ω = a.koopman (t x) b ω * g ω := by
    have hh := hM x g
    rw [Submodule.starProjection_eq_self_iff.mpr (invariants_koopman_mem a α b hb (t x))] at hh
    exact hh
  refine ⟨M,?_,hm⟩
  intro f
  filter_upwards [hZ f] with x hx
  apply Lp.ext
  exact EventuallyEq.trans hx (EventuallyEq.symm (hm x (f x)))

set_option maxHeartbeats 1300000 in
theorem common_twist (hT : ∀ f, Continuous (fun y ↦ a.koopman y f))
    (t : L →L[ℝ] E) {b : H} {c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ c)
    {U : Sections L F →L[ℂ] Sections L H} (hu : Acts U (fun _ ↦ (F).subtypeL)) :
    ∃ (M : L → H →L[ℂ] H) (Z : EndSec L H) (R : EndSec L F), Acts Z M ∧
      (∀ x g, ∀ᵐ ω ∂μ, M x g ω = ((F).starProjection (a.koopman (t x) b) : H) ω * g ω) ∧
      (∀ f, U (R f) = Z (U f)) ∧ TwistsBy a t ((F).starProjection b) Z := by
  obtain ⟨M,Z,m,R,hZ,hR,hM,he⟩ := a.projected_multiplier_lifts n t hT b hc hb
  refine ⟨M,Z,R,hZ,hM,?_,?_⟩
  · intro f
    apply Lp.ext
    filter_upwards [hu (R f),hZ (U f), hu f,hR f] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    exact he _ _
  · intro f
    filter_upwards [hZ f] with x hz
    have h := hM x (f x)
    have hcomm : (F).starProjection (a.koopman (t x) b) = a.koopman (t x) ((F).starProjection b) :=
      congrArg (fun T : H →L[ℂ] H ↦ T b) (invariants_commute_koopman a n (t x)).eq.symm
    rw [hz,← hcomm]
    exact h

private lemma projection_change {V W : Submodule ℂ H}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : V = W) :
    V.starProjection = W.starProjection := by
  subst W
  rfl

set_option maxHeartbeats 1300000 in
theorem character_section_compression [IsFiniteMeasure μ]
    (he : F = normalSpace a (Sum.elim α β) 0) {b : H} (hb : b ∈ G)
    {Z Z' P : EndSec L H} {M M' : L → H →L[ℂ] H}
    (hz : Acts Z M) (hm : ∀ x g, ∀ᵐ ω ∂μ, M x g ω = a.koopman (t x) b ω * g ω)
    (hz' : Acts Z' M')
    (hm' : ∀ x g, ∀ᵐ ω ∂μ, M' x g ω = ((F).starProjection (a.koopman (t x) b) : H) ω * g ω)
    {z : E} [CompleteSpace (normalSpace a β z)]
    (hp : Acts P (fun _ ↦ (normalSpace a β z).starProjection)) (f : Sections L H) :
    P (Z (P f)) = P (Z' (P f)) := by
  apply Lp.ext
  filter_upwards [hp (Z (P f)),hp (Z' (P f)),hz (P f),hz' (P f),hp f] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]
  rw [projection_change he] at hm'
  exact congrArg (fun T : H →L[ℂ] H ↦ T (f x))
    (a.character_multiplier_compression (z := z) α β
      (a.invariants_koopman_mem α b hb (t x)) (hm x) (hm' x))

#print axioms TwistsBy.realize
#print axioms common_twist
#print axioms character_section_compression
end KiwiLean.R403.Transfer.Action
