module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Wave50_8

/-- Pair divisors across sqrt(n). The elementary bound is enough for the
sharp off-list estimate once divisors 2 and 3 are treated separately. -/
theorem divisor_count_elementary (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  let S := Finset.Icc 1 n.sqrt
  have hc : n.divisors ⊆ S ∪ S.image (fun d => n/d) := by
    intro d hd
    have H := Nat.mem_divisors.mp hd
    obtain ⟨c,hc⟩ := H.1
    have hc0 : 0 < c := by
      by_contra hg
      have hh : c = 0 := by omega
      exact H.2 (by simp [hc,hh])
    rcases Nat.le_sqrt_of_eq_mul hc with hh | hh
    · exact Finset.mem_union.mpr (.inl (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hh⟩))
    · refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨c,Finset.mem_Icc.mpr ⟨hc0,hh⟩,?_⟩))
      rw [hc,Nat.mul_div_cancel _ hc0]
  have hUnion := Finset.card_union_le S (S.image (fun d => n/d))
  have hImage : (S.image (fun d => n/d)).card ≤ S.card := Finset.card_image_le
  have H := Finset.card_le_card hc
  have hS : S.card = n.sqrt := by simp [S]
  omega

#print axioms divisor_count_elementary
end KiwiLean.Wave50_8
