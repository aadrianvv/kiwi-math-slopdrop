module

public import KiwiLean.P5a.ClockSeparation

/-! # Mass outside the common targets in a comparison

Variation on the overlaps is estimated by target separation. Away from
the overlaps the relevant clock loss is controlled by the omitted pieces
of the cuts, for both adjacent levels and consecutive precisions. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m : ℕ} {r : ℤ}
    {J L : CutTree} {c c' E F : ℝ}

namespace CutControl
variable (h : CutControl K S z n r d J E)
include h

theorem node_loss (hK : ∀ x, 0 ≤ K x) (hm : m < d) (p : ClockNode (m+1)) :
    (∑ t ∈ times z n (block r d p) \ J (m+1) p, nodeClock K S r d p t) ≤
      2 * (E * width d (m+1)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.loss m hm p) (show (0:ℝ) ≤ 2 by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => parent_blockClock_le hK _ hm p

theorem children_loss (hK : ∀ x, 0 ≤ K x) (hm : m < d) (p : ClockNode m) :
    let U := J (m+1) (clockChild p false) ∪ J (m+1) (clockChild p true)
    (∑ t ∈ times z n (block r d p) \ U, nodeClock K S r d p t) ≤ E * width d m := by
  intro U
  rw [times_split z n hm p, union_sdiff_distrib, sum_union
    ((times_children_disjoint z n r d p).mono sdiff_subset sdiff_subset)]
  have hf (b : Bool) :
      (∑ t ∈ times z n (block r d (clockChild p b)) \ U, nodeClock K S r d p t) ≤
        E * width d (m+1) := by
    have h₁ := h.loss m hm (clockChild p b)
    simp only [parentClock, clockParent_child] at h₁
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => blockClock_nonneg hK _ _)) h₁
    apply sdiff_subset_sdiff (subset_refl _)
    cases b
    · exact subset_union_left
    · exact subset_union_right
  rw [width_split hm, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hf true, hf false]

theorem refinement_loss (h' : CutControl K S z n r d L F)
    (hK : ∀ x, 0 ≤ K x) (hm : m < d) (p : ClockNode (m+1)) :
    (∑ t ∈ J (m+1) p \ L (m+1) p, nodeClock K S r d p t) +
    (∑ t ∈ L (m+1) p \ J (m+1) p, nodeClock K S r d p t) ≤
      2 * (E + F) * width d (m+1) := by
  have h₁ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (h.inside m hm p) (subset_refl (L (m+1) p)))
    (fun t _ _ => show 0 ≤ nodeClock K S r d p t from blockClock_nonneg hK _ _)).trans
    (h'.node_loss hK hm p)
  have h₂ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (h'.inside m hm p) (subset_refl (J (m+1) p)))
    (fun t _ _ => show 0 ≤ nodeClock K S r d p t from blockClock_nonneg hK _ _)).trans
    (h.node_loss hK hm p)
  linarith only [h₁, h₂]

theorem adjacent_loss (hK : ∀ x, 0 ≤ K x) (hm : m + 1 < d) (p : ClockNode (m+1)) :
    let U := J (m+2) (clockChild p false) ∪ J (m+2) (clockChild p true)
    (∑ t ∈ J (m+1) p \ U, nodeClock K S r d p t) +
    (∑ t ∈ U \ J (m+1) p, nodeClock K S r d p t) ≤
      3 * E * width d (m+1) := by
  intro U
  have hu : U ⊆ times z n (block r d p) := by
    rw [times_split z n hm]
    exact union_subset_union (h.inside _ hm _) (h.inside _ hm _)
  have hm' := (Nat.lt_succ_self m).trans hm
  have h₁ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (h.inside m hm' p) (subset_refl U))
    (fun t _ _ => show 0 ≤ nodeClock K S r d p t from blockClock_nonneg hK _ _)).trans
    (h.children_loss hK hm p)
  have h₂ := (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff hu (subset_refl (J (m+1) p)))
    (fun t _ _ => show 0 ≤ nodeClock K S r d p t from blockClock_nonneg hK _ _)).trans
    (h.node_loss hK hm' p)
  linarith only [h₁, h₂]

end CutControl
theorem child_target_bounds (hm : m < d) (p : ClockNode m) (b : Bool) (t : ℕ) :
    canonicalTarget K S z n r d c (m+1) (clockChild p b) t ∈
      Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)) := by
  have hb := canonicalTarget_bounds (K := K) (S := S) (z := z) (n := n)
    (r := r) (d := d) (c := c) (clockChild p b) t
  have h₀ := Nat.cast_nonneg (α := ℝ) (width d (m+1))
  rw [width_split hm, Nat.cast_mul, Nat.cast_ofNat]
  cases b <;> simp only [Set.mem_Icc, left_true, left_false, Int.cast_add, Int.cast_natCast]
    at hb ⊢ <;> constructor <;> linarith only [h₀, hb]

theorem adjacent_separation_unit (hm : m < d) (p : ClockNode m) (b : Bool) (I : Finset ℕ) :
    let U := canonicalTarget K S z n r d c
    maxSeparation I (width d m) (U m p) (U (m+1) (clockChild p b)) ∈ Set.Icc (0 : ℝ) 1 :=
  maxSeparation_unit (Nat.cast_pos.mpr (width_pos d m))
    (fun t _ => canonicalTarget_bounds p t) (fun t _ => child_target_bounds hm p b t)

theorem refinement_separation_unit (p : ClockNode m) (I : Finset ℕ) :
    maxSeparation I (width d m) (canonicalTarget K S z n r d c m p)
      (canonicalTarget K S z n r d c' m p) ∈ Set.Icc (0 : ℝ) 1 :=
  maxSeparation_unit (Nat.cast_pos.mpr (width_pos d m))
    (fun t _ => canonicalTarget_bounds p t) (fun t _ => canonicalTarget_bounds p t)

end KiwiLean.P5a.ClockGrid
