import KiwiLean.R403CharacterCompression
import KiwiLean.R403Sections

/-!
# R403 Part II §4: compression to the smaller invariant section space

The common fixed space is a subspace of the zero-character space of
the second line. Thus the same character-pairing identity that computes
the outer compression also determines the adjoint sandwich on the inner
section space.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403
local notation "adj" => ContinuousLinearMap.adjoint

namespace Trace

variable {L H : Type*}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F G : Submodule ℂ H} [CompleteSpace F] [CompleteSpace G]

theorem adjoint_of_pairing
    {K : Sections L G →L[ℂ] Sections L H} (hk : Acts K (fun _ ↦ G.subtypeL))
    {j : F →L[ℂ] G} (hj : ∀ f : F, (j f : H) = f)
    {J : Sections L F →L[ℂ] Sections L G} (hJ : Acts J (fun _ ↦ j))
    {N : EndSec L G} {Z : EndSec L H} {M M' : L → H →L[ℂ] H}
    (hz : Acts Z M) (hi : ∀ f, K (N f) = Z (K f))
    {R' : EndSec L F} {Z' : EndSec L H}
    {U : Sections L F →L[ℂ] Sections L H} (hu : Acts U (fun _ ↦ F.subtypeL))
    (hz' : Acts Z' M') (hi' : ∀ f, U (R' f) = Z' (U f))
    (pair : ∀ x (g f : F), ⟪(g : H),M x f⟫ = ⟪(g : H),M' x f⟫)
    (f : Sections L F) : R' f = adj J (N (J f)) := by
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk (N (J f)), hk (J f), hJ f, hJ g, hz (K (J f)),
    hu (R' f), hu f, hz' (U f)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [hi,h₅,h₂,h₃] at h₁
  rw [hi',h₈,h₇] at h₆
  rw [h₄]
  change ⟪(g x : H),(R' f x : H)⟫ = ⟪(j (g x) : H),(N (J f) x : H)⟫
  change M x (j (f x) : H) = (N (J f) x : H) at h₁
  change M' x (f x : H) = (R' f x : H) at h₆
  rw [← h₆,← h₁,hj,hj]
  exact (pair x (g x) (f x)).symm

end Trace

namespace Transfer.Action
open Trace

variable {E X I I' I'' L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {α : I → E} {β : I' → E} {n : I'' → E} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "G" => normalSpace a α 0
local notation "F" => normalSpace a n 0

omit [IsFiniteMeasure μ] in
private lemma same_projection {V W : Submodule ℂ H}
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : V = W) :
    V.starProjection = W.starProjection := by
  subst W
  rfl

set_option maxHeartbeats 1300000 in
theorem adjoint_compression (he : F = normalSpace a (Sum.elim α β) 0)
    {b : H} (hb : b ∈ G)
    {K : Sections L G →L[ℂ] Sections L H} (hk : Acts K (fun _ ↦ (G).subtypeL))
    {j : F →L[ℂ] G} (hj : ∀ f : F, (j f : H) = f)
    {J : Sections L F →L[ℂ] Sections L G} (hJ : Acts J (fun _ ↦ j))
    {N : EndSec L G} {Z : EndSec L H} {M M' : L → H →L[ℂ] H}
    (hz : Acts Z M) (hm : ∀ x g, ∀ᵐ ω ∂μ, M x g ω = a.koopman (t x) b ω * g ω)
    (hi : ∀ f, K (N f) = Z (K f))
    {R' : EndSec L F} {Z' : EndSec L H}
    {U : Sections L F →L[ℂ] Sections L H} (hu : Acts U (fun _ ↦ (F).subtypeL))
    (hz' : Acts Z' M')
    (hm' : ∀ x g, ∀ᵐ ω ∂μ, M' x g ω = ((F).starProjection (a.koopman (t x) b) : H) ω * g ω)
    (hi' : ∀ f, U (R' f) = Z' (U f)) (f : Sections L F) :
    R' f = adj J (N (J f)) := by
  have sub : F ≤ normalSpace a β 0 := by
    rw [he,invariants_inf]
    exact inf_le_right
  have inv (x : F) : (x : H) ∈ normalSpace a β 0 := sub x.2
  refine adjoint_of_pairing hk hj hJ hz hi hu hz' hi' ?_ f
  intro x g u
  rw [same_projection he] at hm'
  exact character_multiplier_pairing a α β (invariants_koopman_mem a α b hb (t x))
    (hm x) (hm' x) (inv g) (inv u)

#print axioms adjoint_compression
end Transfer.Action
end KiwiLean.R403
