import KiwiLean.R399.PredampedClass
import KiwiLean.R399.MergeWidth
import KiwiLean.R399.DampedFlip

/-!
# R399: translinearity implies bounded merge-width

For a fixed desired radius r, use the predamped sequence at depth 6r+1.
At each transition a single block flip suffices: for a small old
partition take the trivial flip, otherwise use the symmetric prediction.
The conversion builds a persistent merge sequence on the same vertices.
All width bounds precede the choice of graph.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

universe u

private theorem image_card_independent {V D : Type*} [d : DecidableEq D]
    {e : DecidableEq D} {f : V → D} {X : Finset V} {k : ℕ}
    (h : (@Finset.image V D d f X).card ≤ k) :
    (@Finset.image V D e f X).card ≤ k := by
  rwa [Subsingleton.elim e d]

/-- The ranked implication (4) → (1), with no hypothesis of heredity
and no common trace bound over distinct transductions. -/
theorem Translinear.bounded_merge_width {𝒞 : GraphClass.{u}} (h : Translinear 𝒞) :
    BoundedMergeWidth 𝒞 := by
  intro r
  let t := 6*r+1
  obtain ⟨p,k,H,hseq⟩ := h.damped_sequences t
  let K := max p ((3*(10*k^2+4*H)+1)^t)
  refine ⟨K*2^K,?_⟩
  intro V _ G hG
  obtain ⟨m,B,hstart,hend,hstep⟩ := hseq G hG
  let P (i : ℕ) := openType G.Adj (B i)
  have hi : Function.Injective (P 0) := by
    unfold P
    rw [hstart]
    exact openType_start _
  have hf (x y : V) : P m x = P m y := by
    unfold P
    rw [hend]
    exact openType_end _ _ _
  have hc : ∀ i < m, ∀ ⦃x y⦄, P i x = P i y → P (i+1) x = P (i+1) y :=
    fun i him _ _ he => openType_refines (hstep i him).1 he
  have hs : ∀ ⦃x y⦄, G.Adj x y → G.Adj y x := fun _ _ he => he.symm
  have hsym (x y : V) : G.Adj x y = G.Adj y x := propext ⟨fun h => h.symm,fun h => h.symm⟩
  refine ⟨m,(V ⊕ Finset V) × Finset V,?_⟩
  apply merge_of_chosen_flip G.Adj P m hi hf hc hs r K
  intro i him
  obtain ⟨hsub,hsmall|hdamp⟩ := hstep i him
  · refine ⟨fun _ _ => False,⟨fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩,?_⟩
    intro x
    apply image_card_independent
    exact (image_card_le_labels (P i) _).trans (hsmall.trans (le_max_left _ _))
  · obtain ⟨g,hg,hbound⟩ := exists_damped_flip G.Adj hsym (B i) (B (i+1)) hsub t k H hdamp
    refine ⟨g,hg,?_⟩
    intro x
    apply image_card_independent
    exact (hbound x).trans (le_max_right _ _)

end KiwiLean.R399
