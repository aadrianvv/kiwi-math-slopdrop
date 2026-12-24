import RayResidueProgression

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem ray_full_phase_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (hm : 0<m)
    (r x : ℤ) (F : ℤ→R) :
    (∑ k∈Finset.Icc 0 (r+(m:ℤ)*x),F k) =
      ∑ a : Fin m,∑ j∈Finset.Icc 0 (x+(r-(a.val:ℤ))/(m:ℤ)), F ((a.val:ℤ)+(m:ℤ)*j) := by
  classical
  have hmZ : (0:ℤ)<m := by exact_mod_cast hm
  let S := Finset.Icc 0 (r+(m:ℤ)*x)
  let res : ℤ→Fin m := fun k => ⟨(k%(m:ℤ)).toNat, by
    have H := Int.emod_lt_of_pos k hmZ
    omega⟩
  have hres (a : Fin m) (k : ℤ) : res k=a ↔ k ≡ (a.val:ℤ) [ZMOD (m:ℤ)] := by
    have ha0 : (0:ℤ)≤a.val := by positivity
    have ham : (a.val:ℤ)<m := by exact_mod_cast a.isLt
    have hk0 := Int.emod_nonneg k (by omega : (m:ℤ) ≠ 0)
    rw [Int.ModEq,Int.emod_eq_of_lt ha0 ham]
    constructor
    · intro h
      have hh := congrArg Fin.val h
      change (k%(m:ℤ)).toNat=a.val at hh
      omega
    · intro h
      apply Fin.ext
      change (k%(m:ℤ)).toNat=a.val
      omega
  change (∑ k∈S,F k) = _
  have hS := Finset.sum_fiberwise_eq_sum_filter S Finset.univ res F
  simp only [Finset.mem_univ,Finset.filter_true] at hS
  rw [←hS]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hres,S]
  rw [ray_residue_progression_sum _ _ _ _ hmZ]
  have ha0 : (0:ℤ)≤a.val := by positivity
  have ham : (a.val:ℤ)<m := by exact_mod_cast a.isLt
  have hh : r+(m:ℤ)*x-(a.val:ℤ)=r-(a.val:ℤ)+(m:ℤ)*x := by ring
  rw [sub_zero,Int.ediv_eq_zero_of_lt ha0 ham,neg_zero,hh,
    floor_affine_on_residue _ _ _ (by omega : (m:ℤ)≠0),add_comm ((r-(a.val:ℤ))/(m:ℤ)) x]

#print axioms ray_full_phase_sum
end KiwiLean.P3a
