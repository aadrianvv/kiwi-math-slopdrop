import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace KiwiLean.Wave1_1

/-- The first contact of a rotated supporting hyperplane with a finite
vertex set is attained. It preserves all current contact vertices and
acquires at least one more. If every such rotation is a nonzero functional
on the vertex set, the enlarged face is still proper. -/
theorem support_rotation_first_contact
    {I : Type*} [Fintype I] (f g : I → ℝ)
    (hf : ∀ i, f i ≤ 0) (hg : ∀ i, f i = 0 → g i = 0)
    (hpos : ∃ i, 0 < g i)
    (hproper : ∀ t : ℝ, ∃ j, f j + t*g j ≠ 0) :
    ∃ t > (0 : ℝ), (∀ i, f i+t*g i ≤ 0) ∧
      (∀ i, f i = 0 → f i+t*g i = 0) ∧
      (∃ i, f i < 0 ∧ f i+t*g i = 0) ∧ ∃ i, f i+t*g i < 0 := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => 0 < g i)
  let r (i : I) := -f i / g i
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S r
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hgi : 0 < g i := (Finset.mem_filter.mp hi).2
  have hfi : f i < 0 :=
    lt_of_le_of_ne (hf i) (fun h => hgi.ne' (hg i h))
  have hr : 0 < r i := div_pos (neg_pos.mpr hfi) hgi
  have hbound (j : I) : f j + r i * g j ≤ 0 := by
    by_cases hgj : 0 < g j
    · have hj := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgj⟩)
      have H : r i * g j ≤ -f j := (le_div_iff₀ hgj).mp hj
      linarith
    · have H := mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hgj)
      linarith [hf j]
  obtain ⟨k,hk⟩ := hproper (r i)
  refine ⟨r i, hr, hbound, fun j hj => by rw [hj,hg j hj,mul_zero,add_zero],
    ⟨i,hfi,?_⟩, ⟨k,lt_of_le_of_ne (hbound k) hk⟩⟩
  dsimp [r]
  rw [div_mul_cancel₀ _ hgi.ne', add_neg_cancel]

#print axioms support_rotation_first_contact
end KiwiLean.Wave1_1

