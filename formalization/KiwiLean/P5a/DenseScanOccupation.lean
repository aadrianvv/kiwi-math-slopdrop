module

public import KiwiLean.P5a.DenseScan
public import KiwiLean.P5a.Occupation

/-!
# Dense scans of ordered spatial blocks

Consecutive labels may use the same block. Ordered disjoint time intervals
for these labels form a schedule to which the occupation bound applies.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseScan

open Finset

/-- The common charge bound needed by a dense scan of block clocks
is exactly the occupation score on the enclosing root interval. -/
theorem OrderedBound.of_blocks {K : ℝ → ℝ} (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ)
    {M n H : ℕ} {r : ℤ} {B : ℕ → Finset ℤ}
    (hH : 0 < H) (hne : ∀ i < M, (B i).Nonempty)
    (hB : ∀ i < M, B i ⊆ Ico r (r + H))
    (hord : ∀ i j, i < j → j < M → B i = B j ∨ ∀ x ∈ B i, ∀ y ∈ B j, x ≤ y) :
    OrderedBound (fun i t => blockClock K (B i) (S t)) M n (occupation K S n r H) := by
  intro l u hbounds horder
  apply ordered_blockClock_le_occupation hK S (range M) (fun i => Ico (l i) (u i)) B hH
    (fun i hi => hne i (mem_range.mp hi)) (fun i hi => hB i (mem_range.mp hi))
  · intro i hi t ht
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le (hbounds i (mem_range.mp hi)).2)
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro t hti htj
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hti
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp htj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi₂.trans_le (horder i j h (mem_range.mp hj))).not_ge hj₁
    · exact (hj₂.trans_le (horder j i h (mem_range.mp hi))).not_ge hi₁
  · intro i hi j hj t ht v hv htv
    rcases lt_trichotomy i j with h | h | h
    · exact hord i j h (mem_range.mp hj)
    · exact Or.inl (congrArg B h)
    · have hvt := (mem_Ico.mp hv).2.trans_le
        ((horder j i h (mem_range.mp hi)).trans (mem_Ico.mp ht).1)
      exact False.elim (hvt.not_ge htv)

end KiwiLean.P5a.DenseScan
