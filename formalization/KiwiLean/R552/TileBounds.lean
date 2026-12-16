import KiwiLean.R552.CandidateTile

/-!
# Exact retained counts and the omitted upper error

At the target defect the difference from the full matching count is
bounded by the uniform insertion tail. At every other defect the retained
count is still a lower bound.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile

open Sparse
variable {q d r s : ℕ} (G : SimpleGraph (BlockVertices q d))

def wrong := (additions G (blockGraph q d)).card

lemma candidate_count (r k : ℕ) :
    matchingCount G k =
      (∑ F ∈ candidates G (blockGraph q d) r, bundled G (markers G r) k F) +
      omitted (additions G (blockGraph q d)) r
        (bundled G (additions G (blockGraph q d)) k) := by
  exact split_exposure G (L := markers G r) (W := additions G (blockGraph q d))
    subset_union_left r k

theorem tiles_lower (s r : ℕ) {b : ℕ} (hb : b ≤ q*d) :
    (∑ F : ↥(active G s r), contribution (tile G s r F).cell (tile G s r F).shift b) ≤
      matchingCount G (q*d-b) := by
  classical
  rw [sum_tiles G s r hb,candidate_count G r]
  apply le_add_right
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem tiles_upper (h : ready G s r) :
    (matchingCount G (q*d-s) : ℝ) ≤
      (∑ F : ↥(active G s r), contribution (tile G s r F).cell (tile G s r F).shift s : ℕ) +
      tail (wrong G) d r * matchingCount (blockGraph q d) (q*d-s) := by
  classical
  rw [sum_tiles G s r h.2.2,candidate_count G r,Nat.cast_add]
  have he : (∑ F ∈ active G s r, bundled G (markers G r) (q*d-s) F) =
      ∑ F ∈ candidates G (blockGraph q d) r, bundled G (markers G r) (q*d-s) F := by
    refine sum_subset (filter_subset _ _) ?_
    intro F hF hn
    by_contra he
    exact hn (mem_filter.mpr ⟨hF,h,he⟩)
  rw [he]
  exact add_le_add_right (omitted_graph G (by have := h.2.1; omega) r (q*d-s)) _

lemma wrong_bounded : wrong G ≤ (cutoff (wrong G) d)^2 := by
  have hh : Real.sqrt ((wrong G : ℝ)+d) ≤ cutoff (wrong G) d := Nat.le_ceil _
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (by positivity)] at ht
  exact_mod_cast (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht

#print axioms tiles_lower
#print axioms tiles_upper
end KiwiLean.R552.Profile
