module
public import KiwiLean.Wave16_2Bulk
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

@[expose] public section
namespace KiwiLean.Wave16_2
open Equiv Perm

private theorem back_val {n : ℕ} (hn : 5 ≤ n) {U : Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val = if x.val < n-2 then (x.val+1)%(n-2) else x.val)
    (x : Fin n) : (U⁻¹ x).val =
      if x.val=0 then n-3 else if x.val < n-2 then x.val-1 else x.val := by
  let y := U⁻¹ x
  have h := hU y
  have hy := y.isLt
  have hxy : U y = x := U.apply_symm_apply x
  rw [hxy] at h
  change y.val = _
  by_cases hin : y.val < n-2
  · rw [ite_eq_left hin] at h
    by_cases hw : y.val+1=n-2
    · rw [hw,Nat.mod_self] at h
      rw [ite_eq_left h]; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      split_ifs <;> omega
  · rw [ite_eq_right hin] at h
    split_ifs <;> omega

private theorem reflected_val (n : ℕ) (x : Fin n) : (rev n n x).val = n-1-x.val := by
  simp [rev_val,x.isLt]

/-- For overlap two, the shifted suffix cycle cancels the prefix cycle
except at five explicitly identified positions. -/
theorem overlap_two_fiveCycle {n m k : ℕ} (hn : 5 ≤ n) (hm : m<n) (hk : k<m)
    (ht : m+k=n+2) (ho : Odd n) (hc : Nat.Coprime (n-m) (n-k)) :
    ∃ p ∈ group n m k, p.IsCycle ∧ p.support.card = 5 := by
  have hs : (n-m)+(n-k)=n-2 := by omega
  have ho' : Odd ((n-m)+(n-k)) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-1,by omega⟩
  obtain ⟨U,hu,huv⟩ := exists_bulk_shift_one hm hk (by omega) hc ho'
  simp only [hs] at huv
  let p := rev n n * U⁻¹ * rev n n * U⁻¹
  have hp : p ∈ group n m k := by
    let G := group n m k
    exact G.mul_mem (G.mul_mem (G.mul_mem (revN_mem n m k) (G.inv_mem hu)) (revN_mem n m k)) (G.inv_mem hu)
  have hv (x : Fin n) : (p x).val =
      if x.val=0 then n-2 else if x.val=n-2 then n-1 else if x.val=n-1 then 2
      else if x.val=2 then 1 else if x.val=1 then 0 else x.val := by
    simp only [p,Perm.mul_apply,reflected_val,back_val hn huv]
    have := x.isLt
    split_ifs <;> omega
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-2,by omega⟩
  let c : Fin n := ⟨n-1,by omega⟩
  let d : Fin n := ⟨2,by omega⟩
  let e : Fin n := ⟨1,by omega⟩
  let L := [a,b,c,d,e]
  have nd : L.Nodup := by
    simp [L,a,b,c,d,e,Fin.ext_iff]; omega
  have heq : p = L.formPerm := by
    apply Equiv.ext
    intro x
    apply Fin.ext
    rw [hv]
    have hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
      simp [a,b,c,d,e,Fin.ext_iff]; omega
    have cc : (if x.val=0 then n-2 else if x.val=n-2 then n-1 else if x.val=n-1 then 2
      else if x.val=2 then 1 else if x.val=1 then 0 else x.val) =
      (if x=a then b else if x=b then c else if x=c then d else if x=d then e else if x=e then a else x).val := by
      simp only [a,b,c,d,e,Fin.ext_iff]; split_ifs <;> rfl
    rw [cc]
    congr 1
    rcases hdist with ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
    have := ab.symm
    have := ac.symm
    have := ad.symm
    have := ae.symm
    have := bc.symm
    have := bd.symm
    have := be.symm
    have := cd.symm
    have := ce.symm
    have := de.symm
    by_cases h0 : x = a
    · subst x; simp_all [L,Perm.mul_apply,Equiv.swap_apply_def]
    by_cases h1 : x = b
    · subst x; simp_all [L,Perm.mul_apply,Equiv.swap_apply_def]
    by_cases h2 : x = c
    · subst x; simp_all [L,Perm.mul_apply,Equiv.swap_apply_def]
    by_cases h3 : x = d
    · subst x; simp_all [L,Perm.mul_apply,Equiv.swap_apply_def]
    by_cases h4 : x = e
    · subst x; simp_all [L,Perm.mul_apply]
    simp_all [L,Perm.mul_apply,Equiv.swap_apply_def]
  refine ⟨p,hp,heq ▸ List.isCycle_formPerm nd (by simp [L]),?_⟩
  rw [heq,List.support_formPerm_of_nodup L nd (by simp [L]),List.toFinset_card_of_nodup nd]
  rfl

#print axioms overlap_two_fiveCycle
end KiwiLean.Wave16_2
