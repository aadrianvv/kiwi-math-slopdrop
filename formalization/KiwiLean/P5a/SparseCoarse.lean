module

public import KiwiLean.P5a.SparseCharges
import Mathlib.Tactic.Choose

/-! # Deterministic coarse charges from the spatial mass alone

At width b each relevant parent clock is at most 2M/b. Thus a leaf
costs at most 4nM/b². Using n ≤ H² and at most 2^j leaves at depth j,
this is at most 4M·2^(3j) for the entire depth. Summing below L^4
costs O(M·L^12), which fits the fine-level bit allowance without a
probability event or any upper bound on the density. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid

set_option maxHeartbeats 1000000

variable {m d n j i : ℕ} {r : ℤ} {c M : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

theorem layerIds_card (S : Finset (ClockNode m)) (r : ℤ) (d j : ℕ) :
    (layerIds S r d j).card ≤ 2^j := by
  let T := layerIds S r d j
  have hh (i : ℕ) (hi : i ∈ T) : ∃ p : ClockNode j, label S r d i = ⟨j,p⟩ := by
    have he := (mem_filter.mp hi).2
    revert he
    generalize label S r d i = a
    obtain ⟨k,p⟩ := a
    intro he
    change k = j at he
    subst k
    exact ⟨p,rfl⟩
  choose! f hf using hh
  have h : Set.InjOn f (T : Set ℕ) := by
    intro i hi k hk he
    apply (label_inj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hk).1)).mp
    rw [hf i hi, hf k hk, he]
  exact (card_image_of_injOn h).symm.trans_le ((card_le_univ _).trans_eq (card_clockNode j))

private theorem leafParent_width (d : ℕ) (a : Leaf) : width d a.1 ≤ width d (leafParent a).1 := by
  obtain ⟨k,p⟩ := a
  cases k with
  | zero => exact le_rfl
  | succ k =>
    change width d (k+1) ≤ width d k
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left (Nat.le_succ k) d)

private theorem partial_block (hK : ∀ x, 0 ≤ K x) (hM : 0 ≤ M)
    (hMass : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x-i)) ≤ M)
    {w l : ℕ} (hw : 0 < w) (p : ClockNode l) (hcard : w ≤ 2 * width d l)
    (T : Finset ℕ) (hT : T ⊆ range n) :
    let V := ∑ t ∈ T, blockClock K (block r d p) (U t)
    0 ≤ V ∧ V ≤ n * (2*M/w) := by
  refine ⟨sum_nonneg fun _ _ => blockClock_nonneg hK _ _,?_⟩
  refine le_trans (b := ∑ _ ∈ range n, 2*M/(w:ℝ)) ?_ (by simp)
  refine (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => blockClock_nonneg hK _ _)).trans ?_
  refine sum_le_sum fun t _ => (blockClock_upper hMass _ _).trans ?_
  rw [card_block, div_le_div_iff₀ (Nat.cast_pos.mpr (width_pos _ _)) (Nat.cast_pos.mpr hw)]
  have he : (w:ℝ) ≤ 2 * width d l := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_left he hM).trans_eq (by ring)

private theorem charge_one (hK : ∀ x, 0 ≤ K x) (hM : 0 ≤ M)
    (hMass : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x-i)) ≤ M)
    (hd : m ≤ d) (hn : n ≤ (2^d)^2) (hi : i < (enumerate S r d).length) :
    charge K U S r d c z n i ≤ 4*M*((2:ℝ)^(label S r d i).1)^2 := by
  let a := label S r d i
  let b := label S r d (i-1)
  let w := width d a.1
  let P := fun u => leafClock K U r d (label S r d u)
  let l := SparseGrid.start S r d z n
  let u := finish S r d z n
  let s := spacing S r d c
  let p := SparseScan.ptr P s u
  let q := SparseScan.stop P s l u
  have ha : a.1 ≤ d := (node_depth (mem_leaves.mp (label_mem hi)).1).trans hd
  have hw : 0 < (w:ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  have he : w ≤ 2 * width d b.1 := by
    unfold w a b
    cases i with
    | zero => simp; omega
    | succ i =>
      rw [Nat.add_sub_cancel]
      have h := (scanWidth_next hd hi).2
      unfold scanWidth at h
      exact_mod_cast h
  have hx : w ≤ 2 * width d (leafParent a).1 :=
    (leafParent_width d a).trans (by omega)
  have hy : w ≤ 2 * width d (leafParent b).1 :=
    he.trans (Nat.mul_le_mul_left 2 (leafParent_width d b))
  have hk : Ico (l i) (u i) ⊆ range n :=
    fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le (edgeTime_le _ _ _))
  have hs : Ico (p i) (q i) ⊆ range n :=
    fun _ h => mem_range.mpr ((mem_Ico.mp h).2.trans_le
      ((min_le_right _ (l i)).trans (edgeTime_le _ _ _)))
  let D := density K U z n r d
  let E := n * (2*M/w)
  have h₁ : 0 ≤ SparseScan.interval (P i) (l i) (u i) ∧ SparseScan.interval (P i) (l i) (u i) ≤ E :=
    partial_block (r := r) hK hM hMass (width_pos _ _) (leafParent a).2 hx _ hk
  have h₂ : 0 ≤ (w:ℝ) * D a.1 a.2 ∧ (w:ℝ) * D a.1 a.2 ≤ E := by
    unfold D
    rw [density_eq ha, mul_div_cancel₀ _ hw.ne']
    exact partial_block hK hM hMass (width_pos _ _) a.2
      (show w ≤ 2*w by omega) _ (times_subset _ _ _)
  have h₃ : 0 ≤ SparseScan.interval (P i) (p i) (q i) ∧ SparseScan.interval (P i) (p i) (q i) ≤ E :=
    partial_block (r := r) hK hM hMass (width_pos _ _) (leafParent a).2 hx _ hs
  have h₄ : 0 ≤ SparseScan.interval (P (i-1)) (p i) (q i) ∧
      SparseScan.interval (P (i-1)) (p i) (q i) ≤ E :=
    partial_block (r := r) hK hM hMass (width_pos _ _) (leafParent b).2 hy _ hs
  have hab {x y : ℝ} (h : 0 ≤ x ∧ x ≤ E) (h' : 0 ≤ y ∧ y ≤ E) :
      |x-y| / w ≤ E / w := div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [h,h'],by linarith only [h,h']⟩) hw.le
  refine (add_le_add (hab h₁ h₂) (hab h₃ h₄)).trans ?_
  have hn' : (n:ℝ) ≤ ((2:ℝ)^a.1 * w)^2 := by
    exact_mod_cast (show n ≤ (2^a.1*w)^2 by rw [show 2^a.1*w = 2^d from width_mul ha]; exact hn)
  calc
    _ = 4*M*n / (w:ℝ)^2 := by unfold E; ring
    _ ≤ 4*M*((2:ℝ)^a.1 * w)^2 / (w:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (by positivity)
    _ = 4*M*((2:ℝ)^a.1)^2 := by rw [mul_pow,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]

theorem grouped_coarse (hK : ∀ x, 0 ≤ K x) (hM : 0 ≤ M)
    (hMass : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x-i)) ≤ M)
    (hd : m ≤ d) (hn : n ≤ (2^d)^2) (j : ℕ) :
    grouped S r d (charge K U S r d c z n) j ≤ 4*M*((2:ℝ)^j)^3 := by
  have hh (i) (hi : i ∈ layerIds S r d j) :
      charge K U S r d c z n i ≤ 4*M*((2:ℝ)^j)^2 := by
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    exact (charge_one hK hM hMass hd hn (mem_range.mp hi')).trans_eq (by rw [he])
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : ((layerIds S r d j).card:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast layerIds_card S r d j
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

end KiwiLean.P5a.SparseReplay
