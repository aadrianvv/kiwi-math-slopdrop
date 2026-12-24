module

public import KiwiLean.S0282.Syndrome
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def syndromeHom {q ℓ d : ℕ} (x : Fin d → ZMod q) :
    (Fin ℓ → Fin d → ZMod q) →+ (Fin ℓ → ZMod q) where
  toFun H := syndrome H x
  map_zero' := by
    funext r
    simp [syndrome]
  map_add' H K := by
    funext r
    simp [syndrome, add_mul, Finset.sum_add_distrib]

lemma syndromeHom_surjective {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {x : Fin d → ZMod q} (hx : x ≠ 0) :
    Function.Surjective (syndromeHom (ℓ := ℓ) x) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  simp only [Pi.zero_apply] at hj
  intro s
  let H : Fin ℓ → Fin d → ZMod q := fun r k ↦ if k = j then s r / x j else 0
  refine ⟨H, ?_⟩
  funext r
  simp [syndromeHom, syndrome, H, hj]

lemma card_syndrome_ker_mul {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {x : Fin d → ZMod q} (hx : x ≠ 0) :
    Nat.card {H : Fin ℓ → Fin d → ZMod q // syndrome H x = 0} * q ^ ℓ =
      q ^ (ℓ * d) := by
  classical
  have h := AddSubgroup.card_ker_mul_card_of_surjective
    (syndromeHom_surjective (ℓ := ℓ) hx)
  change Nat.card {H : Fin ℓ → Fin d → ZMod q // syndrome H x = 0} *
    Nat.card (Fin ℓ → ZMod q) =
      Nat.card (Fin ℓ → Fin d → ZMod q) at h
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, ← pow_mul,
    Nat.mul_comm] using h

lemma card_filter_syndrome_eq_zero_mul {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {x : Fin d → ZMod q} (hx : x ≠ 0) :
    (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦ syndrome H x = 0).card * q ^ ℓ =
      q ^ (ℓ * d) := by
  classical
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    (card_syndrome_ker_mul (ℓ := ℓ) (d := d) hx)

def syndromeFailures {q ℓ d : ℕ} [NeZero q] (X : Finset (Fin d → ZMod q)) :
    Finset (Fin ℓ → Fin d → ZMod q) := by
  classical
  exact X.biUnion fun x ↦ Finset.univ.filter fun H ↦ syndrome H x = 0

lemma card_syndromeFailures_mul_le {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (X : Finset (Fin d → ZMod q)) (hX : ∀ x ∈ X, x ≠ 0) :
    (syndromeFailures (ℓ := ℓ) X).card * q ^ ℓ ≤ X.card * q ^ (ℓ * d) := by
  classical
  let Q := q ^ ℓ
  let T := q ^ (ℓ * d)
  have hfiber : ∀ x ∈ X,
      (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦ syndrome H x = 0).card * Q = T := by
    intro x hx
    exact card_filter_syndrome_eq_zero_mul (hX x hx)
  have hmul : (syndromeFailures (ℓ := ℓ) X).card * Q ≤ X.card * T := by
    calc
      (syndromeFailures (ℓ := ℓ) X).card * Q ≤
          (∑ x ∈ X, (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦
            syndrome H x = 0).card) * Q := by
        apply Nat.mul_le_mul_right
        exact Finset.card_biUnion_le
      _ = ∑ x ∈ X, (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦
            syndrome H x = 0).card * Q := by rw [Finset.sum_mul]
      _ = ∑ _x ∈ X, T := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hfiber x hx
      _ = X.card * T := by simp
  exact hmul

lemma four_card_syndromeFailures_lt {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (X : Finset (Fin d → ZMod q)) (hX : ∀ x ∈ X, x ≠ 0)
    (hcard : 4 * X.card < q ^ ℓ) :
    4 * (syndromeFailures (ℓ := ℓ) X).card < q ^ (ℓ * d) := by
  classical
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hQ : 0 < q ^ ℓ := pow_pos hq _
  have hT : 0 < q ^ (ℓ * d) := pow_pos hq _
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ ℓ)
  calc
    4 * (syndromeFailures (ℓ := ℓ) X).card * q ^ ℓ =
        4 * ((syndromeFailures (ℓ := ℓ) X).card * q ^ ℓ) := by ring
    _ ≤ 4 * (X.card * q ^ (ℓ * d)) :=
      Nat.mul_le_mul_left 4 (card_syndromeFailures_mul_le X hX)
    _ = (4 * X.card) * q ^ (ℓ * d) := by ring
    _ < q ^ ℓ * q ^ (ℓ * d) := Nat.mul_lt_mul_of_pos_right hcard hT
    _ = q ^ (ℓ * d) * q ^ ℓ := Nat.mul_comm _ _

lemma exists_syndrome_ne_zero_of_card_lt {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    (X : Finset (Fin d → ZMod q)) (hX : ∀ x ∈ X, x ≠ 0)
    (hcard : X.card < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, ∀ x ∈ X, syndrome H x ≠ 0 := by
  classical
  let Q := q ^ ℓ
  let T := q ^ (ℓ * d)
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hQ : 0 < Q := pow_pos hq _
  have hT : 0 < T := pow_pos hq _
  have hfiber : ∀ x ∈ X,
      (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦ syndrome H x = 0).card * Q = T := by
    intro x hx
    exact card_filter_syndrome_eq_zero_mul (hX x hx)
  have hmul : (syndromeFailures (ℓ := ℓ) X).card * Q ≤ X.card * T := by
    calc
      (syndromeFailures (ℓ := ℓ) X).card * Q ≤
          (∑ x ∈ X, (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦
            syndrome H x = 0).card) * Q := by
        apply Nat.mul_le_mul_right
        exact Finset.card_biUnion_le
      _ = ∑ x ∈ X, (Finset.univ.filter fun H : Fin ℓ → Fin d → ZMod q ↦
            syndrome H x = 0).card * Q := by rw [Finset.sum_mul]
      _ = ∑ _x ∈ X, T := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hfiber x hx
      _ = X.card * T := by simp
  have hlt : (syndromeFailures (ℓ := ℓ) X).card < T := by
    apply Nat.lt_of_mul_lt_mul_right (a := Q)
    calc
      (syndromeFailures (ℓ := ℓ) X).card * Q ≤ X.card * T := hmul
      _ < Q * T := Nat.mul_lt_mul_of_pos_right hcard hT
      _ = T * Q := Nat.mul_comm _ _
  obtain ⟨H, _, hH⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := syndromeFailures (ℓ := ℓ) X) (t := (Finset.univ : Finset (Fin ℓ → Fin d → ZMod q))) (by
      simpa [T, Fintype.card_fun, ZMod.card, ← pow_mul, Nat.mul_comm] using hlt)
  refine ⟨H, ?_⟩
  intro x hx hzero
  apply hH
  change H ∈ X.biUnion fun x ↦ Finset.univ.filter fun H ↦ syndrome H x = 0
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩

end

end KiwiLean.S0282
