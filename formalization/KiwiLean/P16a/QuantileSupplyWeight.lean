module

public import KiwiLean.P16a.DenseLower

/-! A weighted count of subsets of a prime pool. -/
@[expose] public section
namespace KiwiLean.P16a.Quantile
open Finset Filter Real
noncomputable section

def base (S : Finset ℕ) := ∏ p ∈ S, p

def weight (S : Finset ℕ) := (base S : ℝ)⁻¹

variable {P : Finset ℕ} {a : ℝ} {k : ℕ}

private lemma extend_one {p : ℕ} (hp : p ∈ P) (k : ℕ) :
    ∑ S ∈ P.powersetCard k with p ∉ S, weight S * (p:ℝ)⁻¹ =
      ∑ T ∈ P.powersetCard (k+1) with p ∈ T, weight T := by
  refine sum_bij' (fun S _ => insert p S) (fun T _ => T.erase p) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨hs,hp'⟩ := mem_filter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hs,
      by rw [card_insert_of_notMem hp',hc]⟩,mem_insert_self _ _⟩
  · intro T h
    obtain ⟨ht,hp'⟩ := mem_filter.mp h
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht,
      by rw [card_erase_of_mem hp',hc,Nat.add_sub_cancel]⟩,notMem_erase _ _⟩
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · intro S h
    unfold weight base
    rw [prod_insert (mem_filter.mp h).2,Nat.cast_mul,mul_inv,mul_comm]

/-- Every extension to a set of size `k+1` has exactly `k+1` choices of its
last prime. Counting both ways avoids introducing ordered tuples. -/
lemma recurrence (P : Finset ℕ) (k : ℕ) :
    ∑ S ∈ P.powersetCard k, weight S * (∑ p ∈ P \ S, (p:ℝ)⁻¹) =
      ((k:ℝ)+1) * ∑ T ∈ P.powersetCard (k+1), weight T := by
  calc
    _ = ∑ p ∈ P, ∑ S ∈ P.powersetCard k with p ∉ S, weight S * (p:ℝ)⁻¹ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum, sdiff_eq_filter, sum_filter]
    _ = ∑ p ∈ P, ∑ T ∈ P.powersetCard (k+1) with p ∈ T, weight T :=
      sum_congr rfl fun _ hp => extend_one hp k
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul,hc,
        Nat.cast_succ]

theorem weight_lower (ha : 0 < a) (hp : ∀ p ∈ P, (p:ℝ)⁻¹ ≤ a)
    (ht : 2 * k * a ≤ ∑ p ∈ P, (p:ℝ)⁻¹) :
    a ^ k ≤ ∑ S ∈ P.powersetCard k, weight S := by
  induction k with
  | zero => simp [weight, base]
  | succ k ih =>
    rw [Nat.cast_succ] at ht
    have hh := ih (by linarith)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    rw [← recurrence, pow_succ', ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((k:ℝ)+1)*a)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have he := S.sum_le_card_nsmul (fun p => (p:ℝ)⁻¹) a (fun p h => hp p (hs h))
    rw [nsmul_eq_mul,hc] at he
    rw [← sum_sdiff hs] at ht
    rw [mul_comm _ (weight S)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold weight; positivity)

end
end KiwiLean.P16a.Quantile
