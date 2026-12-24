import KiwiLean.P6c.NestedIsomorphism
import KiwiLean.P6c.CoreOrderIso
import KiwiLean.P6c.DegreeDomination

/-! Composition from the actual clean poset to canonical lower centers. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

/-- The order on r bottom centers and n leaves, with the first d i leaves
above center i. The original poset may need to be dualized. -/
def CanonicalUpToDual (V : Type) [PartialOrder V] {r : ℕ} (n : ℕ) (d : Fin r → ℕ) : Prop :=
  let rel := (layerOrder (transposeLayer (canonicalNeighbors n d))).toLE
  Nonempty (@OrderIso V (Fin r ⊕ Fin n) _ rel) ∨
    Nonempty (@OrderIso Vᵒᵈ (Fin r ⊕ Fin n) _ rel)

namespace Structure
variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
  {C : Finset V} {r q K : ℕ}

/-- The degree optimizer need only provide a permutation of the centers.
The same permutation of leaves works for all rows, and the final conclusion
is an isomorphism of the actual order or its dual. -/
theorem Core.canonical_iso (H : Core r q K C) (hclean : ¬coreDefect C)
    (hmax : MaximalAtCount V) (d : Fin r → ℕ) (e : Fin r ≃ ↥C)
    (hd : layerDegree (coreIncidence C) ∘ e = d) :
    CanonicalUpToDual V (Fintype.card V-r) d := by
  let n := Fintype.card V-r
  have hn := nested_transposeLayer (coreIncidence C) (H.clean_nested hclean hmax)
  have hc : Fintype.card ↥(Cᶜ) = n := by
    rw [Fintype.card_coe,card_compl,H.size_eq]
  have he : (fun i ↦ (transposeLayer (coreIncidence C) i).card) ∘ e = d := by
    funext i
    exact (transposeLayer_card (coreIncidence C) (e i)).trans (congrFun hd i)
  obtain ⟨j⟩ : Nonempty (LayerIso (coreIncidence C)
      (transposeLayer (canonicalNeighbors n d))) := by
    simpa only [transposeLayer_twice] using
      (nested_canonical_iso (transposeLayer (coreIncidence C)) hn hc d e he).2
  let : LE (↥C ⊕ ↥(Cᶜ)) := (layerOrder (coreIncidence C)).toLE
  let : LE (Fin r ⊕ Fin n) := (layerOrder (transposeLayer (canonicalNeighbors n d))).toLE
  rcases H.clean_orderIso hclean with ⟨⟨iso⟩⟩|⟨⟨iso⟩⟩
  · exact Or.inl ⟨iso.trans j⟩
  · exact Or.inr ⟨iso.trans j⟩

#print axioms Core.canonical_iso
end Structure
end
end KiwiLean.P6c
