module

public import KiwiLean.P5a.SparseSlots
public import KiwiLean.P5a.SparseCharges
import Mathlib.Tactic.Choose

/-! # Charging the skip intervals to the twelve-slot array

Only the endpoints of the disjoint time intervals change with the
sparse frontier and with the precision. The array of spatial pairs
itself is fixed before sampling. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid

set_option maxHeartbeats 1000000

variable {m d n j i : ℕ} {r : ℤ} {c B : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

def SlotBound (K : ℝ → ℝ) (U : ℕ → ℝ) (n : ℕ) (r : ℤ) (d j : ℕ) (B : ℝ) : Prop :=
  ∀ a b : ℕ → ℕ, (∀ t, a t ≤ b t ∧ b t ≤ n) → (∀ s t, s < t → b s ≤ a t) →
    (∑ k ∈ range (2^j * 12), |∑ t ∈ Ico (a k) (b k),
      (blockClock K (candidate r d j k) (U t) -
        blockClock K (predecessor r d j k) (U t))|) ≤ B

private theorem slot_array (hd : m ≤ d) (hj : 3 ≤ j) (S : Finset (ClockNode m)) (r : ℤ) :
    let T := (layerIds S r d j).erase 0
    ∃ f : ℕ → ℕ, StrictMonoOn f (T : Set ℕ) ∧
      ∀ i ∈ T, f i < 2^j * 12 ∧
        candidate r d j (f i) = source S r d i ∧
        predecessor r d j (f i) = source S r d (i-1) := by
  intro T
  have hh (i : ℕ) (hi : i ∈ T) :
      ∃ k : ℕ, k/12 = index (label S r d i).2 ∧
        candidate r d j k = source S r d i ∧
        predecessor r d j k = source S r d (i-1) := by
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi'
    cases i with
    | zero => contradiction
    | succ i => exact slot_exists hd hj (mem_range.mp hr) he
  choose! f hf hb hg using hh
  have hv (i) (hi : i ∈ T) : i < (enumerate S r d).length ∧ (label S r d i).1 = j := by
    obtain ⟨hr,he⟩ := mem_filter.mp (mem_erase.mp hi).2
    exact ⟨mem_range.mp hr,he⟩
  refine ⟨f,?_,?_⟩
  · intro i hi k hk hik
    obtain ⟨hi',he⟩ := hv i hi
    obtain ⟨hk',he'⟩ := hv k hk
    have hl : lo r d (label S r d i) < lo r d (label S r d k) := by
      rw [label_eq hi', label_eq hk']
      exact List.pairwise_iff_getElem.mp (enumerate_strict hd) _ _ hi' hk' hik
    unfold lo at hl
    have h₁ := (node_depth (mem_leaves.mp (label_mem hi')).1).trans hd
    have h₂ := (node_depth (mem_leaves.mp (label_mem hk')).1).trans hd
    rw [left_eq r h₁,left_eq r h₂,congrArg (width d) he,congrArg (width d) he',
      ← hf i hi,← hf k hk] at hl
    by_contra! h
    have hh' : f k/12 ≤ f i/12 := Nat.div_le_div_right h
    exact hl.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hh') (Nat.cast_nonneg _)) _)
  · intro i hi
    refine ⟨?_,hb i hi,hg i hi⟩
    have h := index_lt (label S r d i).2
    rw [congrArg (fun x => (2:ℕ)^x) (hv i hi).2,← hf i hi] at h
    omega

/-- An ordered comparison for the padded array yields the skip term,
uniform over the selection and cut spacing. -/
theorem grouped_skip (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c/2)
    (hS : S.Nonempty) (hd : m ≤ d) (hj : 3 ≤ j) (hz : IsSchedule r (2^d) z)
    (h : SlotBound K U n r d j B) :
    grouped S r d (skipPart K U S r d c z n) j ≤ B / width d j := by
  let T := (layerIds S r d j).erase 0
  let P := fun i => leafClock K U r d (label S r d i)
  let a := SparseGrid.start S r d z n
  let b := finish S r d z n
  let s := spacing S r d c
  let p := SparseScan.ptr P s b
  let u := SparseScan.stop P s a b
  have hv : SparseScan.Valid P s a b (enumerate S r d).length :=
    scan_valid hK hc hC hS hd hz U n
  obtain ⟨f,hf,hfg⟩ := slot_array hd hj S r
  have hu (i) (hi : i ∈ T) : p i ≤ u i ∧ u i ≤ n := by
    refine ⟨hv.ptr_le_stop (mem_range.mp (mem_filter.mp (mem_erase.mp hi).2).1),?_⟩
    exact (min_le_right _ (a i)).trans (edgeTime_le _ _ _)
  obtain ⟨A,D,hb,ho,he⟩ := pad_intervals T f p u hf hu
    (fun _ _ _ _ h' => SparseScan.stop_order h')
  have hz₀ : skipPart K U S r d c z n 0 = 0 := by
    simp [skipPart,SparseScan.skipError]
  unfold grouped
  rw [← sum_erase _ hz₀]
  have hw := Nat.cast_nonneg (α := ℝ) (width d j)
  refine le_trans ?_ (div_le_div_of_nonneg_right (h A D hb ho) hw)
  rw [sum_div]
  refine sum_le_sum_of_injOn f hf.injOn
    (image_subset_iff.mpr fun i hi => mem_range.mpr (hfg i hi).1) ?_
    (fun _ _ _ => div_nonneg (abs_nonneg _) hw)
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := hfg i hi
  obtain ⟨ha,hd'⟩ := he i hi
  have hj' := (mem_filter.mp (mem_erase.mp hi).2).2
  rw [ha,hd',h₁,h₂,sum_sub_distrib]
  change |SparseScan.interval (P i) (p i) (u i) -
    SparseScan.interval (P (i-1)) (p i) (u i)| / (width d (label S r d i).1:ℝ) ≤ _
  rw [hj']
  exact le_rfl

end KiwiLean.P5a.SparseReplay
