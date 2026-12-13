module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Prod

/-! Disjoint private primes for the chains in the lower-bound construction. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

/-- Assign the constrained indices first. Removing their images leaves
enough room for every other index, even if the pools overlap. -/
private lemma assign_two_pools {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    {A B : Finset ℕ} (hA : S.card ≤ A.card) (hB : Fintype.card ι ≤ B.card)
    (hAB : A ⊆ B) :
    ∃ b : ι → ℕ, Function.Injective b ∧ (∀ i, b i ∈ B) ∧ (∀ i ∈ S, b i ∈ A) := by
  obtain ⟨R, hR, hc⟩ := exists_subset_card_eq hA
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := ↥R)
    (by simpa only [Fintype.card_coe] using hc.ge)
  have he : Fintype.card ↥(Sᶜ) ≤ Fintype.card ↥(B \ R) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, ← hc]
    exact (Nat.sub_le_sub_right hB _).trans (le_card_sdiff _ _)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  let b (i : ι) := if h : i ∈ S then (f ⟨i,h⟩).val else (g ⟨i,mem_compl.mpr h⟩).val
  have hb (i : ι) (hi : i ∈ S) : b i ∈ R := by
    rw [show b i = (f ⟨i,hi⟩).val from dite_eq_left hi]
    exact (f _).property
  have hb' (i : ι) (hi : i ∉ S) : b i ∈ B ∧ b i ∉ R := by
    rw [show b i = (g ⟨i,mem_compl.mpr hi⟩).val from dite_eq_right hi]
    exact mem_sdiff.mp (g _).property
  refine ⟨b, ?_, ?_, fun i hi ↦ hR (hb i hi)⟩
  · intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [b, dite_eq_left hi, dite_eq_left hj] at hij
        exact congrArg Subtype.val (f.injective (Subtype.ext hij))
      · exact ((hb' j hj).2 (hij ▸ hb i hi)).elim
    · by_cases hj : j ∈ S
      · exact ((hb' i hi).2 (hij.symm ▸ hb j hj)).elim
      · simp only [b, dite_eq_right hi, dite_eq_right hj] at hij
        exact congrArg Subtype.val (g.injective (Subtype.ext hij))
  · intro i
    by_cases hi : i ∈ S
    · exact hAB (hR (hb i hi))
    · exact (hb' i hi).1

/-- Assign private primes to m chains of length l+2. Both endpoints lie at or
below W, while every prime lies at or below the square-root cutoff. -/
theorem supply_private_primes {P : Finset ℕ} {m l W n : ℕ}
    (hW : P.card + 2 * m ≤ Nat.primeCounting W)
    (hS : P.card + m * (l + 2) ≤ Nat.primeCounting (Nat.sqrt n))
    (hw : W ≤ Nat.sqrt n) :
    ∃ b : Fin m × Fin (l + 2) → ℕ, Function.Injective b ∧
      (∀ p, (b p).Prime ∧ b p ∉ P ∧ b p ≤ Nat.sqrt n) ∧
      (∀ i, b (i, 0) ≤ W ∧ b (i, Fin.last (l + 1)) ≤ W) := by
  let S := (univ : Finset (Fin m)) ×ˢ ({0, Fin.last (l + 1)} : Finset (Fin (l + 2)))
  have ha : S.card ≤ (Nat.primesLE W \ P).card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [Nat.primesLE_card_eq_primeCounting]
    unfold S
    rw [card_product, card_univ, Fintype.card_fin, card_pair Fin.last_pos.ne, Nat.mul_comm]
    omega
  have hb : Fintype.card (Fin m × Fin (l + 2)) ≤ (Nat.primesLE (Nat.sqrt n) \ P).card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [Nat.primesLE_card_eq_primeCounting, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨b, hi, h, h'⟩ := assign_two_pools S ha hb
    (sdiff_subset_sdiff (Nat.primesLE_mono hw) Subset.rfl)
  refine ⟨b, hi, ?_, fun i ↦ ?_⟩
  · intro p
    obtain ⟨hp, hP⟩ := mem_sdiff.mp (h p)
    exact ⟨Nat.prime_of_mem_primesLE hp, hP, Nat.le_of_mem_primesLE hp⟩
  · constructor
    · exact Nat.le_of_mem_primesLE (mem_sdiff.mp (h' (i, 0) (by simp [S]))).1
    · exact Nat.le_of_mem_primesLE (mem_sdiff.mp (h' (i, Fin.last (l + 1)) (by simp [S]))).1

end KiwiLean.P16a
