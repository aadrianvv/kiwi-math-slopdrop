import P3aDyadicCoverList
import P3aRadialNumeratorOrders

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

theorem profileList_cost (N : ℕ) (g : ℕ → ℕ) :
    cost (profileList N g) = ∑ j ∈ Finset.range N,g j * 2^j := by
  change (Multiset.map (fun j : ℕ => 2^j) (↑(profileList N g) : Multiset ℕ)).sum = _
  rw [profileList,Multiset.sort_eq]
  induction N with
  | zero => simp [profileCopies]
  | succ N ih =>
    rw [show profileCopies (N+1) g = profileCopies N g + Multiset.replicate (g N) N by
      exact Finset.sum_range_succ _ _, Finset.sum_range_succ, Multiset.map_add, Multiset.sum_add,ih]
    simp

def dyadicSuborders (D : Multiset ℕ) (N : ℕ) : Multiset ℕ :=
  (profileCopies N (fun t => D.count (2^(t+1)))).map (fun t => 2^(t+1))

theorem dyadicSuborders_le (D : Multiset ℕ) (N : ℕ) : dyadicSuborders D N ≤ D := by
  apply Multiset.le_iff_count.mpr
  intro n
  by_cases hn : ∃ t : ℕ, n=2^(t+1)
  · obtain ⟨t,rfl⟩ := hn
    have hi : Function.Injective (fun t : ℕ => (2:ℕ)^(t+1)) :=
      (pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).comp
        (fun _ _ h => Nat.succ.inj h)
    unfold dyadicSuborders
    rw [Multiset.count_map_eq_count' _ _ hi t,profileCopies_count]
    split <;> omega
  · have H : n ∉ dyadicSuborders D N := by
      intro h
      obtain ⟨t,_,ht⟩ := Multiset.mem_map.mp h
      exact hn ⟨t,ht.symm⟩
    rw [Multiset.count_eq_zero_of_notMem H]
    exact Nat.zero_le _

theorem dyadicSuborders_sum (D : Multiset ℕ) (N : ℕ) :
    ((dyadicSuborders D N).map Nat.totient).sum =
      cost (profileList N (fun t => D.count (2^(t+1)))) := by
  unfold dyadicSuborders
  rw [Multiset.map_map]
  simp only [Function.comp_def, Nat.totient_prime_pow_succ Nat.prime_two, show 2-1=1 by decide, mul_one]
  rw [←Multiset.sort_eq (r := (·≤·)) (profileCopies N (fun t => D.count (2^(t+1))))]
  rfl

theorem dyadic_cost_le_degree (D : Multiset ℕ) (N : ℕ) (R : ℤ[X])
    (hD : ∀ j ∈ D,1<j) (hR : R=(D.map (fun j => cyclotomic j ℤ)).prod) :
    cost (profileList N (fun t => D.count (2^(t+1)))) ≤ R.natDegree := by
  rw [←dyadicSuborders_sum, hR, natDegree_multiset_prod_of_monic]
  · simp only [Multiset.map_map,Function.comp_def,natDegree_cyclotomic]
    conv_rhs => rw [←Multiset.sub_add_cancel (dyadicSuborders_le D N)]
    rw [Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_left _ _
  · intro P hP
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hP
    exact cyclotomic.monic (by have := hD j hj; omega) ℤ

#print axioms dyadic_cost_le_degree
end KiwiLean.P3a
