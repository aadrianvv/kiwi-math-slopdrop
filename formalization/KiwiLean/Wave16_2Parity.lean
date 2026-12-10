module

public import KiwiLean.Wave16_2Core
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.IndexNormal

@[expose] public section
namespace KiwiLean.Wave16_2
open Equiv Perm
open scoped Classical

/-- Reversing the first s entries fixes the tail and, for odd s, the midpoint. -/
theorem fixedCount_rev {n s : ℕ} (hs : s ≤ n) :
    Fintype.card (Function.fixedPoints (rev n s)) = n - s + s % 2 := by
  classical
  let f (x : Function.fixedPoints (rev n s)) : Fin (n - s + s%2) := by
    have h := congrArg Fin.val x.prop
    change (rev n s x.val).val = _ at h
    rw [rev_val,min_eq_right hs] at h
    refine ⟨if x.val.val < s then n-s else x.val.val-s,?_⟩
    have := x.val.isLt
    split_ifs at * <;> omega
  have hf (x : Function.fixedPoints (rev n s)) :
      (f x).val = if x.val.val < s then n-s else x.val.val-s := rfl
  have hi : Function.Injective f := by
    intro x y hxy
    have hx := congrArg Fin.val x.prop
    have hy := congrArg Fin.val y.prop
    change (rev n s x.val).val = _ at hx
    change (rev n s y.val).val = _ at hy
    rw [rev_val,min_eq_right hs] at hx hy
    have h := congrArg Fin.val hxy
    rw [hf,hf] at h
    apply Subtype.ext; apply Fin.ext
    have := x.val.isLt
    have := y.val.isLt
    split_ifs at * <;> omega
  have hu : Function.Surjective f := by
    intro j
    let i : Fin n := ⟨if j.val < n-s then j.val+s else s/2,by
      have := j.isLt; split_ifs <;> omega⟩
    have hfix : rev n s i = i := by
      apply Fin.ext
      rw [rev_val,min_eq_right hs]
      dsimp [i]
      have := j.isLt
      split_ifs <;> omega
    refine ⟨⟨i,hfix⟩,Fin.ext ?_⟩
    rw [hf]
    dsimp [i]
    have := j.isLt
    split_ifs <;> omega
  simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hu⟩)

def oddLength (s : ℕ) : Prop := s%4 = 2 ∨ s%4 = 3

theorem sign_rev {n s : ℕ} (hs : s ≤ n) :
    Equiv.Perm.sign (rev n s) = if oddLength s then -1 else 1 := by
  classical
  have hsq : rev n s ^ 2 = 1 := by
    simpa only [pow_two,rev_inv] using inv_mul_cancel (rev n s)
  rw [sign_of_pow_two_eq_one hsq,fixedCount_rev hs,Fintype.card_fin,
    show (n-(n-s+s%2))/2 = s/2 by omega]
  by_cases h : oddLength s
  · have ho : Odd (s/2) := ⟨s/4, by unfold oddLength at h; omega⟩
    simp [h,ho.neg_one_pow]
  · have he : Even (s/2) := ⟨s/4, by unfold oddLength at h; omega⟩
    simp [h,he.neg_one_pow]

def oddGenerator (n m k : ℕ) : Prop := oddLength n ∨ oddLength m ∨ oddLength k

theorem top_iff_oddGenerator_of_alt {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (halt : alternatingGroup (Fin n) ≤ group n m k) :
    group n m k = ⊤ ↔ oddGenerator n m k := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hmax := Subgroup.isCoatom_of_index_prime (alternatingGroup.index_eq_two (α:=Fin n) ▸ Nat.prime_two)
  have he : group n m k ≤ alternatingGroup (Fin n) ↔ ¬oddGenerator n m k := by
    rw [group,Subgroup.closure_le]
    simp [Set.insert_subset_iff,Set.singleton_subset_iff,mem_alternatingGroup,
      sign_rev (le_refl n),sign_rev hmn.le,sign_rev (by omega : k ≤ n),oddGenerator]
  constructor
  · intro ht
    by_contra hnot
    have hle := he.mpr hnot
    rw [ht] at hle
    exact hmax.1 (top_unique hle)
  · intro hodd
    exact hmax.2 _ (lt_of_le_not_ge halt (fun h => he.mp h hodd))

#print axioms fixedCount_rev
#print axioms sign_rev
end KiwiLean.Wave16_2
