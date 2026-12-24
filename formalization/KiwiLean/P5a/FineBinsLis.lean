module

public import KiwiLean.P5a.FineBins

/-!
# Realizing a fine-bin word from a monotone subsequence

The interval of width `H` has `H*M` bins numbered from zero. Values below
the interval are assigned the out-of-range label `H*M` to avoid spurious
matches in bin zero caused by natural-number flooring.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

open Finset

noncomputable def bin (z : ℤ) (H M : ℕ) (y : ℝ) : ℕ :=
  if y < z then H*M else ⌊(y - z) * M⌋₊

variable {z : ℤ} {M H k n : ℕ} {y y' : ℝ}

theorem bin_lt (hM : 0 < M) (hy : (z:ℝ) ≤ y) (hy' : y < (z:ℝ) + H) :
    bin z H M y < H*M := by
  rw [bin, ite_eq_right hy.not_gt, Nat.floor_lt
    (mul_nonneg (sub_nonneg.mpr hy) (Nat.cast_nonneg _)), Nat.cast_mul]
  exact mul_lt_mul_of_pos_right (sub_lt_iff_lt_add'.mpr hy') (Nat.cast_pos.mpr hM)

theorem bin_mono (H M : ℕ) (hy : (z:ℝ) ≤ y) (h : y ≤ y') :
    bin z H M y ≤ bin z H M y' := by
  rw [bin, bin, ite_eq_right hy.not_gt, ite_eq_right (hy.trans h).not_gt]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right h _) (Nat.cast_nonneg _))

theorem measurable_bin (z : ℤ) (H M : ℕ) : Measurable (bin z H M) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Nat.floor_mono.measurable.comp ((measurable_id.sub_const (z:ℝ)).mul_const (M:ℝ)))

private theorem exists_indices {x : ℕ → ℝ} (hk : k ≤ lis n x) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ MonotoneOn (walk x) (s : Set ℕ) ∧ k ≤ s.card := by
  classical
  by_cases h : k = 0
  · exact ⟨∅, empty_subset _, by intro i hi; simp at hi, by simp [h]⟩
  unfold lis at hk
  obtain ⟨s, hs, he⟩ := exists_mem_eq_sup _ ⟨∅, empty_mem_powerset (range n)⟩
    (fun s : Finset ℕ => if MonotoneOn (walk x) (s : Set ℕ) then s.card else 0)
  rw [he] at hk
  split at hk
  · exact ⟨s, mem_powerset.mp hs, by assumption, hk⟩
  · omega

/-- Any alphabet map respecting the order of the sampled walk values gives
an ordered demand word of each length up to the LIS. -/
theorem exists_word {x : ℕ → ℝ} {B : ℕ} (f : ℕ → ℕ) (hb : ∀ i < n, f i < B)
    (hf : ∀ i < n, ∀ j < n, walk x i ≤ walk x j → f i ≤ f j) (hk : k ≤ lis n x) :
    ∃ l : List ℕ, l.length = k ∧ l.Pairwise (· ≤ ·) ∧ (∀ j ∈ l, j < B) ∧ count f l n = k := by
  obtain ⟨s, hs, hm, hcard⟩ := exists_indices hk
  let p := (List.range n).filter (fun i => decide (i ∈ s))
  have hp {i : ℕ} : i ∈ p ↔ i ∈ s := by
    simp only [p, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_iff_right_of_imp fun h => mem_range.mp (hs h)
  have hps : p.toFinset = s := by ext; rw [List.mem_toFinset, hp]
  have hlen : s.card = p.length := by
    rw [← hps]
    exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have hp' : p.Sublist (List.range n) := List.filter_sublist
  have he : ((p.map f).take k).length = k := by
    rw [List.length_take, List.length_map, min_eq_left (hcard.trans_eq hlen)]
  refine ⟨(p.map f).take k, he, ?_, ?_, ?_⟩
  · apply List.Pairwise.sublist (List.take_sublist _ _)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range.sublist hp')
    intro i j hi hj hij
    exact hf i (mem_range.mp (hs (hp.mp hi))) j (mem_range.mp (hs (hp.mp hj)))
      (hm (hp.mp hi) (hp.mp hj) hij.le)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((List.take_sublist _ _).subset hj)
    exact hb _ (mem_range.mp (hs (hp.mp hi)))
  · exact ((count_eq_length_iff _ _ _).mpr
      ((List.take_sublist _ _).trans (hp'.map f))).trans he

/-- With the observations shifted to the times 1 through n, the change
of origin is a common translation and therefore preserves order. -/
theorem exists_lis_word (x : ℕ → ℝ) (hM : 0 < M)
    (hrange : ∀ t < n, (z:ℝ) ≤ walk x (t+1) ∧ walk x (t+1) < (z:ℝ) + H)
    (hk : k ≤ lis n (shift 1 x)) :
    ∃ l : List ℕ, l.length = k ∧ l.Pairwise (· ≤ ·) ∧ (∀ j ∈ l, j < H*M) ∧
      count (fun t => bin z H M (walk x (t+1))) l n = k := by
  refine exists_word _ (fun i hi => bin_lt hM (hrange i hi).1 (hrange i hi).2) ?_ hk
  intro i hi j _ hij
  apply bin_mono _ _ (hrange i hi).1
  rw [Nat.add_comm i 1, Nat.add_comm j 1, walk_add, walk_add]
  exact add_le_add_right hij _

end KiwiLean.P5a.FineBins
