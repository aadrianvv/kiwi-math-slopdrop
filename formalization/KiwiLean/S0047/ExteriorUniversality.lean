import Mathlib.Analysis.Complex.Polynomial.Basic
import KiwiLean.S0047.SignTransfer

/-! Any optimal exterior square on a self-conjugate partition has universal ordinary square.
No existence/uniqueness result about our constructed witnesses is assumed. The four allowed
exceptional exterior types are geometrically: one row, one column, or exactly two rows with
second row of length at most two.  At the stated degrees these are precisely the usual four
partitions `(n)`, `(1^n)`, `(n-1,1)`, `(n-2,2)`. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl

private lemma card_le_box (μ : YoungDiagram) : μ.card ≤ μ.colLen 0 * μ.rowLen 0 := by
  have sub : μ.cells ⊆ (Finset.range (μ.colLen 0)) ×ˢ (Finset.range (μ.rowLen 0)) := by
    rintro ⟨i,j⟩ hij
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le _) hij),
      YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl hij)⟩
  simpa only [Finset.card_product, Finset.card_range, YoungDiagram.card] using Finset.card_le_card sub

/-- The nonexceptional labels in the exterior-square clause of Conjecture 10.3. -/
def ExteriorRequired (μ : YoungDiagram) : Prop :=
  μ.colLen 0 ≠ 1 ∧ μ.rowLen 0 ≠ 1 ∧ ¬(μ.colLen 0 = 2 ∧ μ.rowLen 1 ≤ 2)

lemma transpose_required_of_two_rows {n : ℕ} (hn : 10 ≤ n) {μ : YoungDiagram} (t : Tableau n μ)
    (hr : μ.colLen 0 = 2) : ExteriorRequired μ.transpose := by
  have hnμ : n = μ.card := by simpa using Fintype.card_congr t
  have hb := card_le_box μ
  rw [hr, ← hnμ] at hb
  simp only [ExteriorRequired, YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
  omega

private lemma one_row_char {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ) (hr : μ.colLen 0 = 1)
    (g : Equiv.Perm (Fin n)) : (spechtRep t).character g = 1 := by
  have hu : ∀ a b : Fin (μ.colLen 0), a = b := by
    intro a b; apply Fin.ext; have ha := a.isLt; have hb := b.isLt; omega
  let : Subsingleton (Fin n → Fin (μ.colLen 0)) := ⟨fun f h => funext (fun i => hu _ _)⟩
  let : Nonempty (Fin n → Fin (μ.colLen 0)) := ⟨rowWord t⟩
  let : Unique (Fin n → Fin (μ.colLen 0)) := uniqueOfSubsingleton (rowWord t)
  have hdim : Module.finrank ℂ (Specht t) = 1 := by
    have hb := Submodule.finrank_le (spechtSub t).toSubmodule
    have hw : Module.finrank ℂ (WordSpace n (μ.colLen 0)) = 1 := by simp [WordSpace]
    rw [hw] at hb
    have hb2 : Module.finrank ℂ (Specht t) ≤ 1 := hb
    have hp : 0 < Module.finrank ℂ (Specht t) := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨polytabloid t, mem_cyclic _ _⟩, fun h => polytabloid_ne_zero t (congrArg Subtype.val h)⟩
    omega
  have hg : spechtRep t g = LinearMap.id := by
    apply LinearMap.ext; intro x; apply Subtype.ext; funext w
    change x.val (w ∘ g) = x.val w
    exact congrArg x.val (Subsingleton.elim _ _)
  simp [Representation.character, hg, LinearMap.trace_id, hdim]

private lemma one_row_multiplicity {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (hr : μ.colLen 0 = 1) : kronecker a a t = 1 := by
  classical
  let : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let := specht_irreducible a
  have h := Representation.char_orthonormal (spechtRep a) (spechtRep a)
  have hself : Nonempty ((spechtRep a).Equiv (spechtRep a)) := ⟨.refl _⟩
  simp only [ite_eq_left hself] at h
  have hinv (g : Equiv.Perm (Fin n)) : (spechtRep a).character g = (spechtRep a).character g⁻¹ :=
    (congrFun (Representation.char_iso (spechtSelfDual a)) g).trans (Representation.char_dual _ _)
  apply Nat.cast_injective (R := ℂ)
  rw [kronecker_square_character, Nat.cast_one, ← h]
  congr 1; apply Finset.sum_congr rfl; intro g _
  rw [one_row_char t hr, mul_one, pow_two]
  exact congrArg ((spechtRep a).character g * ·) (hinv g)

/-- The trivial constituent always occurs exactly once in the full square of a complex Specht. -/
theorem trivial_square_multiplicity {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (hr : μ.colLen 0 = 1) : kronecker a a t = 1 := one_row_multiplicity a t hr

/-- Sign occurs exactly once across both flip sectors of the square of any self-conjugate
Specht. The two sectors cannot both contain it, irrespective of how a witness was constructed. -/
theorem sign_occurs_exactly_once {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ)
    (ha : α.transpose = α) (hc : μ.rowLen 0 = 1) :
    signedMultiplicity a t true + signedMultiplicity a t false = 1 := by
  rw [signedMultiplicity_sum, self_conjugate_square_transpose a ha t]
  exact one_row_multiplicity a (transposeTableau t) (by simpa only [YoungDiagram.colLen_transpose] using hc)

/-- The universal final clause holds for any single self-conjugate source satisfying exterior
coverage, without assuming its symmetric-square coverage or the location of its sign constituent. -/
theorem universal_of_optimal_exterior {n : ℕ} (hn : 10 ≤ n) {α : YoungDiagram} (a : Tableau n α)
    (ha : α.transpose = α) (h : ∀ (μ : YoungDiagram) (t : Tableau n μ),
      ExteriorRequired μ → 0 < signedMultiplicity a t false)
    {μ : YoungDiagram} (t : Tableau n μ) : 0 < kronecker a a t := by
  by_cases hr : μ.colLen 0 = 1
  · rw [one_row_multiplicity a t hr]; decide
  by_cases hc : μ.rowLen 0 = 1
  · rw [self_conjugate_square_transpose a ha t, one_row_multiplicity a (transposeTableau t)
      (by simpa only [YoungDiagram.colLen_transpose] using hc)]
    decide
  by_cases hnarrow : μ.colLen 0 = 2 ∧ μ.rowLen 1 ≤ 2
  · rw [self_conjugate_square_transpose a ha t, ← signedMultiplicity_sum]
    have hp := h _ (transposeTableau t) (transpose_required_of_two_rows hn t hnarrow.1)
    omega
  · rw [← signedMultiplicity_sum]
    have hp := h _ t ⟨hr,hc,hnarrow⟩
    omega

#print axioms sign_occurs_exactly_once
#print axioms universal_of_optimal_exterior
end
end KiwiLean.S0047
