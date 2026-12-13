module

public import KiwiLean.P15c.BlocksRank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Block selection in §1. The digit positions are numbered from one.
A block is represented by its first position. Its designated center is
the first position plus `L / 2` (integer division). We move the blocks by
multiples of L, which suffices to make them disjoint. -/

@[expose] public section
namespace KiwiLean.P15c
open Finset Module

variable {F : Type} [Field F] {E : Type} [AddCommGroup E] [Module F E] {m t s K L : ℕ}

/-- The independence condition defining a quality parameter at most t. -/
def PrefixIndependent (F : Type) [Field F] {E : Type} [AddCommGroup E] [Module F E]
    (c : Fin s → ℕ → E) (m t : ℕ) : Prop :=
  ∀ a : Fin s → ℕ, (∑ j, a j) ≤ m - t →
    LinearIndependent F (fun p : (j : Fin s) × Fin (a j) ↦ c p.1 (p.2.val + 1))

/-- Restrict an independent prefix family to any injectively indexed collection
of positions inside it. -/
theorem PrefixIndependent.restrict {c : Fin s → ℕ → E} (h : PrefixIndependent F c m t)
    {ι : Type} (a : Fin s → ℕ) (ha : (∑ j, a j) ≤ m - t)
    (j : ι → Fin s) (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ a (j i))
    (inj : Function.Injective fun i ↦ (j i, p i)) :
    LinearIndependent F (fun i ↦ c (j i) (p i)) := by
  let f (i : ι) : (j : Fin s) × Fin (a j) :=
    ⟨j i, ⟨p i - 1, by have := hp i; omega⟩⟩
  let g (x : (j : Fin s) × Fin (a j)) := (x.1, x.2.val + 1)
  have he (i : ι) : g (f i) = (j i, p i) := by
    simp only [g, f, Nat.sub_add_cancel (hp i).1]
  have hi : Function.Injective f := by
    intro x y hxy
    exact inj ((he x).symm.trans ((congrArg g hxy).trans (he y)))
  convert (h a ha).comp f hi using 1
  funext i
  simp only [Function.comp_apply, f, Nat.sub_add_cancel (hp i).1]

namespace Blocks
variable {d n : ℕ}

/-- First d coordinates move forward by the same amount, the next moves
back by their total displacement. -/
private def moving (n L : ℕ) (i : Fin K) : Fin (d + 1) → ℕ :=
  Fin.lastCases (n - d * (i.val * L)) (fun _ ↦ n + i.val * L)

private lemma moving_bounds (hn : (d + 2) * (K * L) ≤ n) (hl : 0 < L)
    (i : Fin K) (j : Fin (d + 1)) :
    L + 1 ≤ moving n L i j ∧ moving n L i j + L ≤ n + K * L := by
  have hi : i.val * L + L ≤ K * L := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right L i.isLt
  have h₁ := Nat.mul_le_mul_left d (show i.val * L ≤ K * L by omega)
  rw [Nat.add_mul, Nat.two_mul] at hn
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · rw [moving, Fin.lastCases_last]
    omega
  · rw [moving, Fin.lastCases_castSucc]
    omega

private lemma moving_sum (hn : (d + 2) * (K * L) ≤ n) (i : Fin K) :
    (∑ j : Fin (d + 1), moving n L i j) = (d + 1) * n := by
  have h₁ := Nat.mul_le_mul_left d (Nat.mul_le_mul_right L i.isLt.le)
  rw [Nat.add_mul, Nat.two_mul] at hn
  rw [Fin.sum_univ_castSucc]
  simp only [moving, Fin.lastCases_castSucc, Fin.lastCases_last, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_add, Nat.add_mul, one_mul]
  omega

private lemma moving_separated (hd : 0 < d) (hn : (d + 2) * (K * L) ≤ n)
    (j : Fin (d + 1)) {i i' : Fin K} (hi : i < i') :
    moving n L i j + L ≤ moving n L i' j ∨ moving n L i' j + L ≤ moving n L i j := by
  have h₁ : i.val * L + L ≤ i'.val * L := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right L (show i.val + 1 ≤ i'.val from hi)
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp only [moving, Fin.lastCases_last]
    have h₂ := Nat.mul_le_mul_left d h₁
    rw [Nat.mul_add] at h₂
    have h₃ := Nat.mul_le_mul_left d (Nat.mul_le_mul_right L i'.isLt.le)
    have h₄ := Nat.le_mul_of_pos_left L hd
    rw [Nat.add_mul, Nat.two_mul] at hn
    omega
  · simp only [moving, Fin.lastCases_castSucc]
    omega

private lemma moving_injective (hd : 0 < d) (hn : (d + 2) * (K * L) ≤ n) (hl : 0 < L) :
    Function.Injective (fun p : Fin K × Fin (d + 1) × Fin L ↦
      (p.2.1.castSucc, moving n L p.1 p.2.1 - L / 2 + p.2.2.val)) := by
  rintro ⟨i, j, l⟩ ⟨i', j', l'⟩ h
  simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
  obtain ⟨rfl, h⟩ := h
  have ha := moving_bounds hn hl i j
  have hb := moving_bounds hn hl i' j
  rcases lt_trichotomy i i' with hi | rfl | hi
  · have := moving_separated hd hn j hi
    omega
  · have : l = l' := by omega
    rw [this]
  · have := moving_separated hd hn j hi
    omega

private lemma moving_independent {c : Fin (d + 2) → ℕ → E}
    (h : PrefixIndependent F c m t) (hd : 0 < d) (hl : 0 < L)
    (hn : (d + 2) * (K * L) ≤ n) (ha : (d + 1) * (n + K * L) ≤ m - t) :
    LinearIndependent F (fun p : Fin K × Fin (d + 1) × Fin L ↦
      c p.2.1.castSucc (moving n L p.1 p.2.1 - L / 2 + p.2.2.val)) := by
  let a : Fin (d + 2) → ℕ := Fin.lastCases 0 (fun _ ↦ n + K * L)
  have hsum : (∑ j, a j) ≤ m - t := by
    rw [Fin.sum_univ_castSucc]
    simpa only [a, Fin.lastCases_last, Fin.lastCases_castSucc, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, add_zero] using ha
  refine h.restrict a hsum (fun p : Fin K × Fin (d + 1) × Fin L ↦ p.2.1.castSucc)
    (fun p ↦ moving n L p.1 p.2.1 - L / 2 + p.2.2.val) ?_ (moving_injective hd hn hl)
  rintro ⟨i, j, l⟩
  have := moving_bounds hn hl i j
  simp only [a, Fin.lastCases_castSucc]
  omega

private lemma fixed_independent {c : Fin (d + 2) → ℕ → E}
    (h : PrefixIndependent F c m t) {z : ℕ} (hz : 1 ≤ z) (hu : z + L ≤ m - t) :
    LinearIndependent F (fun l : Fin L ↦ c (Fin.last (d + 1)) (z + l.val)) := by
  let a : Fin (d + 2) → ℕ := Fin.lastCases (z + L) (fun _ ↦ 0)
  have hsum : (∑ j, a j) ≤ m - t := by
    rw [Fin.sum_univ_castSucc]
    simpa only [a, Fin.lastCases_last, Fin.lastCases_castSucc, sum_const_zero, zero_add] using hu
  refine h.restrict a hsum (fun _ ↦ Fin.last (d + 1)) (fun l : Fin L ↦ z + l.val) ?_ ?_
  · intro l
    simp only [a, Fin.lastCases_last]
    omega
  · intro l l' h
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Fin.ext h.2

private lemma choose {c : Fin (d + 2) → ℕ → E} (h : PrefixIndependent F c m t)
    (hd : 0 < d) (hk : 0 < K) (hl : 0 < L)
    (hn : t + (d + 2) * (K * L) ≤ n) (hm : (d + 2) * n ≤ m) :
    ∃ start : Fin (d + 2) → ℕ,
      (∀ j, 1 ≤ start j ∧ start j + L ≤ m + 1) ∧
      (∑ j, (start j + L / 2)) = m + 1 ∧
      K * finrank F (LinearMap.ker (Fintype.linearCombination F
        (fun p : Fin (d + 2) × Fin L ↦ c p.1 (start p.1 + p.2.val)))) ≤ L := by
  have hn' : (d + 2) * (K * L) ≤ n := by omega
  have hp : (d + 1) * (n + K * L) ≤ m - t := by
    apply Nat.le_sub_of_add_le
    linarith only [hn, hm, Nat.zero_le (K * L)]
  let z := m + 1 - (d + 1) * n - L / 2
  have hn₀ := Nat.le_mul_of_pos_left L hk
  have ha : L + 1 + t ≤ n := by
    rw [Nat.add_mul, Nat.two_mul] at hn
    omega
  have hb : (d + 1) * n + n ≤ m := by linarith only [hm]
  have hc : n ≤ (d + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos d)
  have hz : 1 ≤ z := by unfold z; omega
  have hu : z + L ≤ m - t := by unfold z; omega
  let starts (i : Fin K) : Fin (d + 2) → ℕ :=
    Fin.lastCases z (fun j ↦ moving n L i j - L / 2)
  let family (i : Fin K) (p : Fin (d + 2) × Fin L) := c p.1 (starts i p.1 + p.2.val)
  obtain ⟨i, hi⟩ := small_relation_space F hk family
    (fun l : Fin L ↦ c (Fin.last (d + 1)) (z + l.val))
    (by intros; simp only [family, starts, Fin.lastCases_last]) (fixed_independent h hz hu)
    (by simpa only [family, starts, Fin.lastCases_castSucc] using moving_independent h hd hl hn' hp)
  refine ⟨starts i, ?_, ?_, hi⟩
  · intro j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp only [starts, Fin.lastCases_last]
      omega
    · simp only [starts, Fin.lastCases_castSucc]
      have := moving_bounds hn' hl i j
      have : n + K * L ≤ (d + 1) * (n + K * L) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
      omega
  · rw [Fin.sum_univ_castSucc]
    simp only [starts, Fin.lastCases_castSucc, Fin.lastCases_last]
    have he (j : Fin (d + 1)) : moving n L i j - L / 2 + L / 2 = moving n L i j :=
      Nat.sub_add_cancel (by have := moving_bounds hn' hl i j; omega)
    simp only [he, moving_sum hn' i]
    unfold z
    omega

end Blocks

/-- Block selection at any admissible length. The relation bound is
`dim R ≤ L / K`, written without division. -/
theorem exists_blocks {c : Fin s → ℕ → E} (h : PrefixIndependent F c m t)
    (hs : 3 ≤ s) (hk : 0 < K) (hl : 0 < L) (hm : s * (t + s * (K * L)) ≤ m) :
    ∃ start : Fin s → ℕ, (∀ j, 1 ≤ start j ∧ start j + L ≤ m + 1) ∧
      (∑ j, (start j + L / 2)) = m + 1 ∧
      K * finrank F (LinearMap.ker (Fintype.linearCombination F
        (fun p : Fin s × Fin L ↦ c p.1 (start p.1 + p.2.val)))) ≤ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
  have hn : t + (d + 2) * (K * L) ≤ m / (d + 2) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hm)
  exact Blocks.choose h (by omega) hk hl hn (Nat.mul_div_le m (d + 2))

/-- The paper's prescribed block length satisfies the size condition for
`exists_blocks` whenever it is positive and the number of choices dominates t. -/
theorem admissible_block_length (hs : 3 ≤ s) (ht : t ≤ K)
    (hL : L ≤ m / (100 * s ^ 2 * K)) (hl : 0 < L) :
    s * (t + s * (K * L)) ≤ m := by
  have ha := Nat.mul_le_mul_left (100 * s ^ 2 * K) hL
  have hb := ha.trans (Nat.mul_div_le m _)
  have hc : t ≤ s * (K * L) := ht.trans
    ((Nat.le_mul_of_pos_right K hl).trans (Nat.le_mul_of_pos_left _ (by omega)))
  linarith only [hb, Nat.mul_le_mul_left s hc, Nat.zero_le (s ^ 2 * K * L)]

/-- Both forms of the rank bound in §1 for the concrete choice of L. -/
theorem exists_rank_blocks {c : Fin s → ℕ → E} (h : PrefixIndependent F c m t)
    (hs : 3 ≤ s) (hk : 0 < K) (ht : t ≤ K)
    (hL : L = m / (100 * s ^ 2 * K)) (hl : 0 < L) :
    ∃ start : Fin s → ℕ, (∀ j, 1 ≤ start j ∧ start j + L ≤ m + 1) ∧
      (∑ j, (start j + L / 2)) = m + 1 ∧
      let family := fun p : Fin s × Fin L ↦ c p.1 (start p.1 + p.2.val)
      K * finrank F (LinearMap.ker (Fintype.linearCombination F family)) ≤ L ∧
        K * (s * L) ≤ K * finrank F (Submodule.span F (Set.range family)) + L := by
  obtain ⟨start, hpos, hsum, hr⟩ :=
    exists_blocks h hs hk hl (admissible_block_length hs ht hL.le hl)
  exact ⟨start, hpos, hsum, hr, block_rank F _ hr⟩

end KiwiLean.P15c
