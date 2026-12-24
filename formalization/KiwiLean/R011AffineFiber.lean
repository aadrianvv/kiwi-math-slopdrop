import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic
import Mathlib.Data.Finset.SymmDiff

namespace KiwiLean.R011

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Two fibers of a positive-weight sum obey the sum-of-two-levels bound.
Adjoin a dummy point whose weight is the difference of the fiber values.
The lifted family is a single fiber, hence an antichain in the larger cube. -/
theorem card_two_fibers (F : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, 0 < w i) (lo hi : ℝ) (hlt : lo < hi)
    (hF : ∀ S ∈ F, (∑ i ∈ S, w i) = lo ∨ (∑ i ∈ S, w i) = hi) :
    F.card ≤ (Fintype.card α + 1).choose ((Fintype.card α + 1) / 2) := by
  classical
  let e : α ↪ Option α := ⟨some, Option.some_injective α⟩
  let g (S : Finset α) := if (∑ i ∈ S, w i) = lo
    then insert none (S.map e) else S.map e
  let W : Option α → ℝ := fun i => i.elim (hi - lo) w
  have hpos : ∀ i, 0 < W i := by
    intro i
    cases i with
    | none => exact sub_pos.mpr hlt
    | some i => exact hw i
  have hnone (S : Finset α) : none ∉ S.map e := by
    simp [e]
  have hg (S : Finset α) (i : α) : some i ∈ g S ↔ i ∈ S := by
    by_cases h : (∑ j ∈ S, w j) = lo <;> simp [g, h, e]
  have hinj : Function.Injective g := by
    intro S T h
    ext i
    rw [← hg S i, ← hg T i, h]
  have hsum (S : Finset α) (hS : S ∈ F) : ∑ i ∈ g S, W i = hi := by
    have hm : ∑ i ∈ S.map e, W i = ∑ i ∈ S, w i := by
      rw [Finset.sum_map]
      rfl
    rcases hF S hS with h | h
    · rw [show g S = insert none (S.map e) from by simp [g, h],
        Finset.sum_insert (hnone S), hm, h]
      change hi - lo + lo = hi
      ring
    · have hne : (∑ i ∈ S, w i) ≠ lo := by rw [h]; exact ne_of_gt hlt
      rw [show g S = S.map e from by simp [g, hne], hm, h]
  have hac : IsAntichain (· ⊆ ·) (↑(F.image g) : Set (Finset (Option α))) := by
    intro U hU V hV hne hUV
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hV
    have hs : g S ⊂ g T := ssubset_of_subset_of_ne hUV hne
    have hh : (∑ i ∈ g S, W i) < ∑ i ∈ g T, W i := by
      rw [← Finset.sum_sdiff hUV]
      have hp : 0 < ∑ i ∈ g T \ g S, W i :=
        Finset.sum_pos (fun i _ => hpos i) (Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hs))
      linarith
    rw [hsum S hS, hsum T hT] at hh
    exact lt_irrefl _ hh
  simpa only [Finset.card_image_of_injective F hinj, Fintype.card_option] using hac.sperner

open scoped symmDiff

/-- The local exposure bound: with every exposed coefficient nonzero, at most
the middle layer in one extra dimension can satisfy a binary affine constraint. -/
theorem card_binary_affine_fiber (F : Finset (Finset α)) (w : α → ℝ)
    (hw : ∀ i, w i ≠ 0) (b : ℝ)
    (hF : ∀ S ∈ F, b + (∑ i ∈ S, w i) = 0 ∨ b + (∑ i ∈ S, w i) = 1) :
    F.card ≤ (Fintype.card α + 1).choose ((Fintype.card α + 1) / 2) := by
  classical
  let N := (univ : Finset α).filter (fun i => w i < 0)
  let c : ℝ := ∑ i ∈ N, w i
  have shift (S : Finset α) :
      (∑ i ∈ N ∆ S, |w i|) + c = ∑ i ∈ S, w i := by
    have hexpand (T : Finset α) (v : α → ℝ) :
        (∑ i ∈ T, v i) = ∑ i : α, if i ∈ T then v i else 0 := by
      rw [← Finset.sum_filter]
      congr
      ext i
      simp
    dsimp only [c]
    rw [hexpand (N ∆ S), hexpand N, hexpand S, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i < 0
    · by_cases hs : i ∈ S <;> simp [Finset.mem_symmDiff, N, h, hs, abs_of_neg h]
    · by_cases hs : i ∈ S <;> simp [Finset.mem_symmDiff, N, h, hs, abs_of_nonneg (le_of_not_gt h)]
  have hcard := card_two_fibers (F.image (N ∆ ·)) (fun i => |w i|)
    (fun i => abs_pos.mpr (hw i)) (-b - c) (1 - b - c) (by linarith)
    (by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      have hh := shift S
      rcases hF S hS with h | h
      · left; linarith
      · right; linarith)
  simpa only [Finset.card_image_of_injective F (symmDiff_right_injective N)] using hcard

#print axioms card_two_fibers
#print axioms card_binary_affine_fiber

end KiwiLean.R011
