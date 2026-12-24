import KiwiLean.S0047.PaddedMN
import KiwiLean.S0047.IndexedMNCache

namespace KiwiLean.S0047
open Finset

def reducedNodeOK (D : List ℕ → ℤ) (F : MNCache) (e : MNEntry) : Bool :=
  match e.cycles with
  | [] => e.value == D e.shape
  | k::c =>
    let S := sparseLower e.shape (e.shape.sum-k)
    decide (∀ v ∈ S, (F v c).isSome = true) &&
      (e.value == ∑ v ∈ S, rowRimWeight e.shape v * (F v c).getD 0)

def indexedReducedOK (entries : Array MNEntry) (fuel : ℕ) (D : List ℕ → ℤ) : Bool :=
  entries.toList.all (reducedNodeOK D (indexedMN entries fuel))

theorem indexedReduced_correct (entries : Array MNEntry) (fuel : ℕ) (D : List ℕ → ℤ)
    (h : indexedReducedOK entries fuel D = true) {u c : List ℕ} {z : ℤ}
    (hz : indexedMN entries fuel u c = some z) : z = mnWithIdentity D u c := by
  induction c generalizing u z with
  | nil =>
    obtain ⟨e,hm,hu,hc,he⟩ := indexedMN_cited _ _ hz
    have hc' := List.all_eq_true.mp h e (by simpa using hm)
    simpa [reducedNodeOK,hu,hc,he,mnWithIdentity] using hc'
  | cons k c ih =>
    obtain ⟨e,hm,hu,hc,he⟩ := indexedMN_cited _ _ hz
    have hc' := List.all_eq_true.mp h e (by simpa using hm)
    simp only [reducedNodeOK,hu,hc,he,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc'
    rw [mnWithIdentity,hc'.2]
    apply sum_congr rfl
    intro w hw
    have hy := hc'.1 w hw
    cases hx : indexedMN entries fuel w c with
    | none => simp [hx] at hy
    | some y => simp only [Option.getD_some]; rw [ih hx]

#print axioms indexedReduced_correct
end KiwiLean.S0047
