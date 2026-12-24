module

public import KiwiLean.P5a.DenseScanOccupation
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Sliding windows and padding for the comparisons of skipped marks

Equal-width spatial intervals need not be disjoint for their clocks to
obey the occupation bound. Choose the *same* relative offset in every
window to obtain an ordered assignment of cells, then average the offset.
Empty temporal slots can be inserted freely into an ordered scan. -/

@[expose] public section
namespace KiwiLean.P5a
open Finset
open scoped BigOperators

variable {K : ℝ → ℝ} {M n w H : ℕ} {r : ℤ}

private theorem shifted_clock (K : ℝ → ℝ) (x : ℝ) (l : ℤ) (w : ℕ) :
    blockClock K (Ico l (l+w)) x =
      𝔼 a ∈ Ico (0:ℤ) w, cellClock K (l+a) x := by
  have he : (Ico l (l+w)).card = (Ico (0:ℤ) w).card := by simp [Int.card_Ico]
  rw [blockClock, expect_eq_sum_div_card, expect_eq_sum_div_card, he]
  congr 1
  symm
  refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i _ j _ hij
    exact add_left_cancel hij
  · intro j hj
    rw [mem_Ico] at hj
    exact ⟨j-l, mem_Ico.mpr (by omega), by omega⟩

theorem DenseScan.OrderedBound.of_sliding (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ)
    (hH : 0 < H) (hw : 0 < w) (g : ℕ → ℤ)
    (hsub : ∀ i < M, r ≤ g i ∧ g i + w ≤ r + H)
    (hmono : Monotone g) :
    DenseScan.OrderedBound (fun i t => blockClock K (Ico (g i) (g i+w)) (S t)) M n
      (occupation K S n r H) := by
  intro l u hbounds horder
  let I := fun i => Ico (l i) (u i)
  have ht (i) (hi : i ∈ range M) : I i ⊆ range n :=
    fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le (hbounds i (mem_range.mp hi)).2)
  have hd : (↑(range M) : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t hi' hj' => ?_
    have h₁ := mem_Ico.mp hi'
    have h₂ := mem_Ico.mp hj'
    rcases lt_or_gt_of_ne hij with h | h
    · exact (h₁.2.trans_le (horder i j h (mem_range.mp hj))).not_ge h₂.1
    · exact (h₂.2.trans_le (horder j i h (mem_range.mp hi))).not_ge h₁.1
  have hp (a) (ha : a ∈ Ico (0:ℤ) w) :
      (∑ i ∈ range M, ∑ t ∈ I i, cellClock K (g i + a) (S t)) ≤ occupation K S n r H := by
    refine partial_score_le_occupation hK S (range M) I (fun i => g i + a) hH ?_ ht hd ?_
    · intro i hi
      have hh := hsub i (mem_range.mp hi)
      rw [mem_Ico] at ha ⊢
      omega
    · intro i hi j _ t ht' v hv htv
      apply add_le_add_left
      apply hmono
      by_contra! h
      exact ((mem_Ico.mp hv).2.trans_le ((horder j i h (mem_range.mp hi)).trans
        (mem_Ico.mp ht').1)).not_ge htv
  have he := expect_le (show (Ico (0:ℤ) w).Nonempty from
    ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩) hp
  simp_rw [expect_sum_comm] at he
  simp_rw [shifted_clock]
  exact he

namespace SparseReplay

/-- Fill unused slots by empty intervals. The finite family can be
chosen after seeing the path. -/
theorem pad_intervals (T : Finset ℕ) (f a b : ℕ → ℕ)
    (hf : StrictMonoOn f (T : Set ℕ))
    (hb : ∀ i ∈ T, a i ≤ b i ∧ b i ≤ n)
    (ho : ∀ i ∈ T, ∀ j ∈ T, i < j → b i ≤ a j) :
    ∃ A B : ℕ → ℕ, (∀ t, A t ≤ B t ∧ B t ≤ n) ∧
      (∀ s t, s < t → B s ≤ A t) ∧ ∀ i ∈ T, A (f i) = a i ∧ B (f i) = b i := by
  let F (t i : ℕ) := if f i < t then b i else if f i = t then a i else 0
  let G (t i : ℕ) := if f i ≤ t then b i else 0
  let A (t) := T.sup (F t)
  let B (t) := T.sup (G t)
  have hAB (t) : A t ≤ B t ∧ B t ≤ n := by
    constructor
    · refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup (f := G t) hi)
      have := (hb i hi).1
      unfold F G
      split_ifs <;> omega
    · refine Finset.sup_le fun i hi => ?_
      unfold G
      split
      · exact (hb i hi).2
      · exact Nat.zero_le _
  refine ⟨A,B,hAB,?_,?_⟩
  · intro s t hst
    refine Finset.sup_le fun i hi => le_trans ?_ (Finset.le_sup (f := F t) hi)
    unfold G F
    split_ifs <;> omega
  · intro i hi
    have hu (j) (hj : j ∈ T) : F (f i) j ≤ a i ∧ G (f i) j ≤ b i := by
      rcases lt_trichotomy j i with h | rfl | h
      · have hh := hf hj hi h
        have hji := ho j hj i hi h
        simp only [F,G,ite_eq_left hh,ite_eq_left hh.le]
        exact ⟨hji, hji.trans (hb i hi).1⟩
      · simp [F,G]
      · have hh := hf hi hj h
        simp [F,G,hh.not_gt,hh.ne',hh.not_ge]
    refine ⟨le_antisymm (Finset.sup_le fun j hj => (hu j hj).1) ?_,
      le_antisymm (Finset.sup_le fun j hj => (hu j hj).2) ?_⟩
    · exact le_trans (by simp [F] : a i ≤ F (f i) i) (Finset.le_sup hi)
    · exact le_trans (by simp [G] : b i ≤ G (f i) i) (Finset.le_sup hi)

end SparseReplay
end KiwiLean.P5a
