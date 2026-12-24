module

public import KiwiLean.S0282.Random
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

def supportEntries {d : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin d → α) : List (Fin d × α) := by
  classical
  exact ((Finset.univ.filter fun j ↦ x j ≠ 0).sort (· ≤ ·)).map fun j ↦ (j, x j)

lemma length_supportEntries {d : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin d → α) : (supportEntries x).length = coordWeight x := by
  classical
  simp [supportEntries, coordWeight]

lemma mem_supportEntries_iff {d : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin d → α} {j : Fin d} {a : α} :
    (j, a) ∈ supportEntries x ↔ x j ≠ 0 ∧ a = x j := by
  classical
  simp [supportEntries, eq_comm]

lemma supportEntries_injective {d : ℕ} {α : Type*} [Zero α] [DecidableEq α] :
    Function.Injective (supportEntries (α := α) (d := d)) := by
  classical
  intro x y hxy
  funext j
  by_cases hx : x j = 0
  · by_cases hy : y j = 0
    · rw [hx, hy]
    · have hy' : (j, y j) ∈ supportEntries y :=
        mem_supportEntries_iff.mpr ⟨hy, rfl⟩
      rw [← hxy] at hy'
      exact ((mem_supportEntries_iff.mp hy').1 hx).elim
  · have hx' : (j, x j) ∈ supportEntries x :=
      mem_supportEntries_iff.mpr ⟨hx, rfl⟩
    rw [hxy] at hx'
    exact (mem_supportEntries_iff.mp hx').2

def codeLists (α : Type*) [Fintype α] [DecidableEq α] (t : ℕ) : Finset (List α) := by
  classical
  exact (Finset.range (t + 1)).biUnion fun k ↦
    (Finset.univ : Finset (Fin k → α)).image List.ofFn

lemma mem_codeLists_of_length_le {α : Type*} [Fintype α] [DecidableEq α]
    {l : List α} {t : ℕ} (hl : l.length ≤ t) : l ∈ codeLists α t := by
  classical
  change l ∈ (Finset.range (t + 1)).biUnion fun k ↦
    (Finset.univ : Finset (Fin k → α)).image List.ofFn
  apply Finset.mem_biUnion.mpr
  refine ⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hl), ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩

lemma card_codeLists_le (α : Type*) [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (t : ℕ) :
    (codeLists α t).card ≤ (t + 1) * (Fintype.card α) ^ t := by
  classical
  calc
    (codeLists α t).card ≤ ∑ k ∈ Finset.range (t + 1),
        ((Finset.univ : Finset (Fin k → α)).image List.ofFn).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (t + 1), (Fintype.card α) ^ k := by
      apply Finset.sum_le_sum
      intro k _
      calc
        ((Finset.univ : Finset (Fin k → α)).image List.ofFn).card ≤
            (Finset.univ : Finset (Fin k → α)).card := Finset.card_image_le
        _ = (Fintype.card α) ^ k := by simp
    _ ≤ ∑ _k ∈ Finset.range (t + 1), (Fintype.card α) ^ t := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.pow_le_pow_right hα (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = (t + 1) * (Fintype.card α) ^ t := by simp

def shortVectors (α : Type*) [Fintype α] [Zero α] [DecidableEq α]
    {d : ℕ} (t : ℕ) : Finset (Fin d → α) := by
  classical
  exact Finset.univ.filter fun x ↦ x ≠ 0 ∧ coordWeight x ≤ t

lemma card_shortVectors_le_codeLists (α : Type*) [Fintype α] [Zero α] [DecidableEq α]
    {d : ℕ} (t : ℕ) :
    (shortVectors α (d := d) t).card ≤ (codeLists (Fin d × α) t).card := by
  classical
  apply Finset.card_le_card_of_injOn supportEntries
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    apply mem_codeLists_of_length_le
    rw [length_supportEntries]
    exact hx'.2
  · intro x _ y _ hxy
    exact supportEntries_injective hxy

lemma card_shortVectors_le (α : Type*) [Fintype α] [Zero α] [DecidableEq α]
    (hα : 0 < Fintype.card α) {d : ℕ} (hd : 0 < d) (t : ℕ) :
    (shortVectors α (d := d) t).card ≤
      (t + 1) * (d * Fintype.card α) ^ t := by
  classical
  calc
    (shortVectors α (d := d) t).card ≤ (codeLists (Fin d × α) t).card :=
      card_shortVectors_le_codeLists α t
    _ ≤ (t + 1) * (Fintype.card (Fin d × α)) ^ t := by
      apply card_codeLists_le
      simp [Fintype.card_prod, hd, hα]
    _ = (t + 1) * (d * Fintype.card α) ^ t := by simp

lemma card_shortVectors_zmod_le {q d : ℕ} [NeZero q]
    (hq : 0 < q) (hd : 0 < d) (t : ℕ) :
    (shortVectors (ZMod q) (d := d) t).card ≤ (t + 1) * (d * q) ^ t := by
  simpa [ZMod.card] using card_shortVectors_le (ZMod q) (by simpa [ZMod.card] using hq) hd t

lemma exists_noShortKernel_of_card_shortVectors_lt {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {t : ℕ} (hcard : (shortVectors (ZMod q) (d := d) t).card < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, NoShortKernel H t := by
  classical
  obtain ⟨H, hH⟩ := exists_syndrome_ne_zero_of_card_lt (ℓ := ℓ)
    (shortVectors (ZMod q) (d := d) t) (by
      intro x hx
      exact (Finset.mem_filter.mp hx).2.1) hcard
  refine ⟨H, ?_⟩
  intro x hs hx
  by_contra hweight
  have hle : coordWeight x ≤ t := Nat.le_of_not_gt hweight
  have hxmem : x ∈ shortVectors (ZMod q) (d := d) t := by
    simp [shortVectors, hx, hle]
  exact hH x hxmem hs

lemma exists_noShortKernel_of_bound_lt {q ℓ d : ℕ} [Fact (Nat.Prime q)]
    {t : ℕ} (hd : 0 < d) (hbound : (t + 1) * (d * q) ^ t < q ^ ℓ) :
    ∃ H : Fin ℓ → Fin d → ZMod q, NoShortKernel H t := by
  apply exists_noShortKernel_of_card_shortVectors_lt
  apply lt_of_le_of_lt (card_shortVectors_zmod_le (Fact.out : Nat.Prime q).pos hd t)
  exact hbound

lemma exists_noShortKernel {q d : ℕ} [Fact (Nat.Prime q)] {t : ℕ} (hd : 0 < d) :
    ∃ ℓ : ℕ, ∃ H : Fin ℓ → Fin d → ZMod q, NoShortKernel H t := by
  have hqNat : 1 < q := (Fact.out : Nat.Prime q).one_lt
  have hq : (1 : ℝ) < q := by exact_mod_cast hqNat
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt
    (((t + 1) * (d * q) ^ t : ℕ) : ℝ) hq
  have hbound : (t + 1) * (d * q) ^ t < q ^ ℓ := by exact_mod_cast hℓ
  obtain ⟨H, hH⟩ := exists_noShortKernel_of_bound_lt (ℓ := ℓ) hd hbound
  exact ⟨ℓ, H, hH⟩

end

end KiwiLean.S0282
