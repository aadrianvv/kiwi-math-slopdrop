module

public import KiwiLean.P5a.Lis

/-! Reversal of increments and the deterministic Erdős–Szekeres product bound. -/

@[expose] public section

namespace KiwiLean.P5a

open Finset

/-- Reverse the increments used by the first `n` positions. -/
def reverseIndex (n j : ℕ) : ℕ := if j < n - 1 then n - 2 - j else j

theorem reverseIndex_involutive (n : ℕ) : Function.Involutive (reverseIndex n) := by
  intro j
  unfold reverseIndex
  split_ifs <;> omega

theorem reverseIndex_injective (n : ℕ) : Function.Injective (reverseIndex n) :=
  (reverseIndex_involutive n).injective

theorem walk_reverseIndex (n : ℕ) (x : ℕ → ℝ) (i : ℕ) (hi : i < n) :
    walk (x ∘ reverseIndex n) i = walk x (n - 1) - walk x (n - 1 - i) := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    have step (f : ℕ → ℝ) (j : ℕ) : walk f (j + 1) = walk f j + f j := sum_range_succ f j
    rw [step, ih (by omega), Function.comp_apply, reverseIndex, ite_eq_left (by omega),
      show n - 1 - i = n - 2 - i + 1 by omega, step,
      show n - 1 - (i + 1) = n - 2 - i by omega]
    abel

private theorem lis_reverse_le (n : ℕ) (x : ℕ → ℝ) :
    lis n x ≤ lis n (x ∘ reverseIndex n) := by
  apply lis_le
  intro s hs hm
  have lt {i : ℕ} (hi : i ∈ s) : i < n := mem_range.mp (hs hi)
  have hinj : Set.InjOn (fun i => n - 1 - i) (s : Set ℕ) := by
    intro i hi j hj he
    have := lt hi
    have := lt hj
    change n - 1 - i = n - 1 - j at he
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_lis
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    have := lt ha
    exact mem_range.mpr (by omega)
  intro i hi j hj hij
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  have ha' := lt ha
  have hb' := lt hb
  rw [walk_reverseIndex _ _ _ (by omega), walk_reverseIndex _ _ (n - 1 - b) (by omega),
    Nat.sub_sub_self (by omega : a ≤ n - 1), Nat.sub_sub_self (by omega : b ≤ n - 1)]
  exact sub_le_sub_left (hm hb ha (by omega)) _

/-- Reversing increments both reverses and negates positions up to translation. -/
theorem lis_reverseIndex (n : ℕ) (x : ℕ → ℝ) : lis n (x ∘ reverseIndex n) = lis n x := by
  refine le_antisymm ((lis_reverse_le n _).trans_eq ?_) (lis_reverse_le n x)
  have he : (x ∘ reverseIndex n) ∘ reverseIndex n = x := by
    funext i
    exact congrArg x (reverseIndex_involutive n i)
  rw [he]

private def Preds (x : ℕ → ℝ) (i : ℕ) (s : Finset ℕ) : Prop :=
  MonotoneOn (walk x) (s : Set ℕ) ∧ ∀ k ∈ s, walk x k ≤ walk x i

/- Maximum number of predecessors in a subsequence ending at `i`. -/
open Classical in
private noncomputable def predRank (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  ((range i).powerset.filter (Preds x i)).sup card

private theorem predRank_witness (x : ℕ → ℝ) (i : ℕ) :
    ∃ s : Finset ℕ, s ⊆ range i ∧ Preds x i s ∧ s.card = predRank x i := by
  classical
  have he : ∅ ∈ (range i).powerset.filter (Preds x i) := by
    simp [Preds, MonotoneOn]
  obtain ⟨s, hs, hr⟩ := exists_mem_eq_sup _ ⟨_, he⟩ card
  exact ⟨s, mem_powerset.mp (mem_filter.mp hs).1, (mem_filter.mp hs).2, hr.symm⟩

private theorem predRank_insert (x : ℕ → ℝ) (i : ℕ) :
    ∃ t : Finset ℕ, t ⊆ range (i + 1) ∧ Preds x i t ∧ t.card = predRank x i + 1 := by
  obtain ⟨s, hs, ⟨hm, hb⟩, hr⟩ := predRank_witness x i
  have hlt {k : ℕ} (hk : k ∈ s) : k < i := mem_range.mp (hs hk)
  refine ⟨insert i s, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [range_add_one]
    exact insert_subset_insert i hs
  · intro a ha b hb' hab
    rcases mem_insert.mp ha with rfl | hma <;> rcases mem_insert.mp hb' with rfl | hmb
    · exact le_rfl
    · exact False.elim ((not_lt_of_ge hab) (hlt hmb))
    · exact hb _ hma
    · exact hm hma hmb hab
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact le_rfl
    · exact hb _ hk
  · rw [card_insert_of_notMem (fun hi => (lt_irrefl i) (hlt hi)), hr]

private theorem predRank_lt (x : ℕ → ℝ) {i n : ℕ} (hi : i < n) : predRank x i < lis n x := by
  obtain ⟨t, ht, ⟨hm, _⟩, hr⟩ := predRank_insert x i
  exact Nat.succ_le_iff.mp (hr.ge.trans (card_le_lis (ht.trans (range_mono hi)) hm))

private theorem predRank_strict (x : ℕ → ℝ) {i j : ℕ} (hij : i < j)
    (h : walk x i ≤ walk x j) : predRank x i < predRank x j := by
  classical
  obtain ⟨t, ht, ⟨hm, hb⟩, hr⟩ := predRank_insert x i
  apply Nat.succ_le_iff.mp
  rw [Nat.succ_eq_add_one, ← hr]
  exact le_sup (f := card) (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.trans (range_mono hij)),
      (show Preds x j t from ⟨hm, fun k hk => (hb k hk).trans h⟩)⟩)

private theorem rank_pair_ne (x : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    (predRank x i, predRank (-x) i) ≠ (predRank x j, predRank (-x) j) := by
  intro he
  rcases le_total (walk x i) (walk x j) with h | h
  · exact (predRank_strict x hij h).ne (congrArg Prod.fst he)
  · have h' : walk (-x) i ≤ walk (-x) j := by
      simpa only [walk, Pi.neg_apply, sum_neg_distrib] using neg_le_neg h
    exact (predRank_strict (-x) hij h').ne (congrArg Prod.snd he)

/-- Erdős–Szekeres for the observation times of a walk. -/
theorem le_lis_mul_lis_neg (n : ℕ) (x : ℕ → ℝ) : n ≤ lis n x * lis n (-x) := by
  have hi : Function.Injective (fun i => (predRank x i, predRank (-x) i)) := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (rank_pair_ne x h he)
    · exact h
    · exact False.elim (rank_pair_ne x h he.symm)
  have h := card_le_card_of_injOn (s := range n) (t := range (lis n x) ×ˢ range (lis n (-x)))
    _ (fun _ hi => mem_product.mpr ⟨mem_range.mpr (predRank_lt x (mem_range.mp hi)),
      mem_range.mpr (predRank_lt (-x) (mem_range.mp hi))⟩) hi.injOn
  simpa only [card_product, card_range] using h

/-- Arithmetic mean form for integration against a sign-symmetric law. -/
theorem sqrt_le_mean_lis_neg (n : ℕ) (x : ℕ → ℝ) :
    Real.sqrt n ≤ ((lis n x : ℝ) + lis n (-x)) / 2 := by
  have h : (n : ℝ) ≤ (lis n x : ℝ) * lis n (-x) := by exact_mod_cast le_lis_mul_lis_neg n x
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith only [h, sq_nonneg ((lis n x : ℝ) - lis n (-x))]⟩

end KiwiLean.P5a
