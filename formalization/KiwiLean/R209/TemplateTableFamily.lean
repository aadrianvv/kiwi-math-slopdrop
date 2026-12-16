import KiwiLean.R209.TemplateTable
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# R209: the full-size index table from supplied small orders

All 96 coefficient vectors are used, including the zero vector.
Enough field triples give a common restricted alphabet, and enough
coefficient vectors give exactly p^32 table labels.
-/

namespace KiwiLean.R209

variable {p r b : ℕ}

/-- A polynomial of degree at most 95 represented by all 96 coefficients. -/
abbrev PolynomialIndex (r : ℕ) := Fin 96 → ZMod r

def indexPolynomial (z : PolynomialIndex r) : Polynomial (ZMod r) :=
  Polynomial.ofFn 96 z

theorem indexPolynomial_injective :
    Function.Injective (indexPolynomial (r := r)) :=
  Polynomial.injective_ofFn 96

theorem indexPolynomial_degree_le (z : PolynomialIndex r) :
    (indexPolynomial z).natDegree ≤ 95 :=
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by decide) z)

theorem mem_range_indexPolynomial_iff (f : Polynomial (ZMod r)) :
    f ∈ Set.range (indexPolynomial (r := r)) ↔ f.natDegree ≤ 95 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact indexPolynomial_degree_le z
  · intro hf
    exact ⟨Polynomial.toFn 96 f,
      Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hf)⟩

variable [Fact p.Prime] [Fact r.Prime]

theorem card_polynomialIndex : Fintype.card (PolynomialIndex r) = r ^ 96 := by
  simp only [PolynomialIndex, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Every polynomial index labels a distinct position of the supplied
small-order family. -/
noncomputable def polynomialIndexRank : PolynomialIndex r ≃ Fin (r ^ 96) :=
  Fintype.equivFinOfCardEq card_polynomialIndex

/-- At least p field triples lets us restrict all slots to the very same
embedded p-letter alphabet. -/
theorem exists_common_restricted_alphabet (enoughLetters : p ≤ r ^ 3) :
    Nonempty (ZMod p ↪ Letter (ZMod r)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod, ZMod.card, pow_succ, pow_zero, Nat.one_mul, Nat.mul_assoc]
    using enoughLetters

/-- The §4.3 table has exactly p^32 available indices and the asserted
1540*b*r bound for distinct indices. The family of low-LCS orders and
the two numerical relations are explicit inputs to this construction. -/
theorem exists_polynomial_template_table (smallOrders : Fin (r ^ 96) → (ZMod r ≃ Fin r))
    (small : ∀ u v, u ≠ v → commonOrderLength (smallOrders u) (smallOrders v) ^ 2 ≤ 16 * r)
    (enoughLetters : p ≤ r ^ 3) (enoughSlots : 95 * r ≤ b) :
    ∃ table : Fin (p ^ 32) → SlotTemplate p b,
      ∀ a c, a ≠ c → templateScore (table a) (table c) ≤ 1540 * b * r := by
  let retained := Classical.choice (exists_common_restricted_alphabet enoughLetters)
  have enoughRows : p ^ 32 ≤ r ^ 96 := by
    calc
      p ^ 32 ≤ (r ^ 3) ^ 32 := Nat.pow_le_pow_left enoughLetters 32
      _ = r ^ 96 := (pow_mul _ _ _).symm
  let select : Fin (p ^ 32) ↪ PolynomialIndex r :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, card_polynomialIndex] using enoughRows))
  let ranks (a : Fin (p ^ 32)) : Fin (r ^ 96) := polynomialIndexRank (select a)
  have ranksInj : Function.Injective ranks :=
    (polynomialIndexRank (r := r)).injective.comp select.injective
  refine ⟨fun a => polynomialTemplate retained (indexPolynomial (select a)) (smallOrders (ranks a)), ?_⟩
  intro a c ne
  exact polynomialTemplate_score_le retained (indexPolynomial (select a)) (indexPolynomial (select c))
    (smallOrders (ranks a)) (smallOrders (ranks c))
    (fun h => ne (select.injective (indexPolynomial_injective h)))
    (indexPolynomial_degree_le _) (indexPolynomial_degree_le _) enoughSlots
    (small _ _ (fun h => ne (ranksInj h)))

end KiwiLean.R209
