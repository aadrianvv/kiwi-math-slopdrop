import KiwiLean.R193SymplecticVolume
import OAI.Geometry.PolarProducts.Model

/-!
Exact model-level handoff for OpenAI's PolarProducts proof. The full
embedding theorem is an explicit input, not imported or asserted here.
-/
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff

namespace KiwiLean.R193OAIEmbeddingHandoff

open R193SymplecticVolume
open R193UpperCollision (Space)
open R193ProductEndpoint (ReverseVolumeProductBound)

private theorem asUnitWitness {n : ℕ} {K : Set (Eucl n)}
    (h : OAI.SymmetricPolar.HasSymplecticEmbedding
      (OAI.SymmetricPolar.capacityBall n Real.pi) (OAI.SymmetricPolar.polarProduct K)) :
    Nonempty (UnitSymplecticWitness K) := by
  have eq : OAI.SymmetricPolar.capacityBall n Real.pi = unitPhaseBall n :=
    capacityPi_eq_unitPhaseBall n
  obtain ⟨e, smooth, injective, maps, preserves⟩ := h
  rw [eq] at smooth injective maps preserves
  refine ⟨⟨e, smooth.differentiableOn (by simp), ?_, maps, preserves⟩⟩
  intro x hx y hy he
  exact congrArg Subtype.val (injective.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)

/-- The exact type of the original PolarProducts LowerBound export. -/
def EmbeddingSupplier : Prop :=
  ∀ {n : ℕ} {K : Set (OAI.SymmetricPolar.Position n)},
    OAI.SymmetricPolar.IsSymmetricConvexBody K → ∀ {c : ℝ}, 0 < c → c < 4 →
      OAI.SymmetricPolar.HasSymplecticEmbedding
        (OAI.SymmetricPolar.capacityBall n c) (OAI.SymmetricPolar.polarProduct K)

theorem reverseVolume_from_OAI_embedding {n : ℕ} (K : Set (Space n))
    (hn : 1 ≤ n) (compact : IsCompact K) (convex : Convex ℝ K)
    (origin : (0 : Space n) ∈ interior K) (symmetric : ∀ x ∈ K, -x ∈ K)
    (embedding : EmbeddingSupplier) : ReverseVolumeProductBound K := by
  have body : OAI.SymmetricPolar.IsSymmetricConvexBody (euclideanBody K) :=
    ⟨euclideanBody_compact K compact, euclideanBody_convex K convex,
      ⟨0, euclideanBody_origin K origin⟩, euclideanBody_symmetric K symmetric⟩
  obtain ⟨w⟩ := asUnitWitness (embedding body Real.pi_pos Real.pi_lt_four)
  exact reverseVolume_of_unitSymplectic K hn compact.measurableSet w

end KiwiLean.R193OAIEmbeddingHandoff
