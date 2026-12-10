module

public import KiwiLean.Wave16_2Core

import Mathlib.GroupTheory.Perm.Cycle.Type

/-! An explicit three-cycle at the one-point overlap of two pancake intervals. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Perm

/-- Conjugate the short prefix reversal by the product of the two longer ones. -/
def shiftedRev (n m k : ℕ) : Equiv.Perm (Fin n) :=
  let P := rev n n * rev n m
  P * rev n k * P⁻¹

private theorem shiftPerm_val {n m : ℕ} (hm : m ≤ n) (x : Fin n) :
    ((rev n n * rev n m) x).val =
      if x.val < m then n-m+x.val else n-1-x.val := by
  rw [mul_apply, rev_val, min_self, ite_eq_left (Fin.isLt _), rev_val, min_eq_right hm]
  split <;> omega

/-- The conjugate is precisely the reversal of the interval starting at
`n-m`, of length `k`. -/
theorem shiftedRev_val {n m k : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (x : Fin n) :
    (shiftedRev n m k x).val =
      if n-m ≤ x.val ∧ x.val < n-m+k then 2*(n-m)+k-1-x.val else x.val := by
  let P := rev n n * rev n m
  obtain ⟨y,rfl⟩ := P.surjective x
  have hP (z : Fin n) : (P z).val =
      if z.val < m then n-m+z.val else n-1-z.val := shiftPerm_val hm z
  have hInv : P⁻¹ (P y) = y := P.left_inv y
  change ((P * rev n k * P⁻¹) (P y)).val = _
  simp only [mul_apply, hInv]
  by_cases hy : y.val < k
  · have hR : (rev n k y).val = k-1-y.val := by
      rw [rev_val, min_eq_right (hkm.trans hm), ite_eq_left hy]
    have hRY : (rev n k y).val < m := by rw [hR]; omega
    rw [hP (rev n k y), ite_eq_left hRY, hR, hP y, ite_eq_left (hy.trans_le hkm)]
    split_ifs <;> omega
  · have hyfix : rev n k y = y := by
      apply Fin.ext
      rw [rev_val, min_eq_right (hkm.trans hm), ite_eq_right hy]
    rw [hyfix, hP y]
    split_ifs <;> omega

theorem shiftedRev_mem (n m k : ℕ) : shiftedRev n m k ∈ group n m k := by
  let G := group n m k
  have hP := G.mul_mem (revN_mem n m k) (revM_mem n m k)
  exact G.mul_mem (G.mul_mem hP (revK_mem n m k)) (G.inv_mem hP)

/-- Squaring the product cancels the non-overlapping pairs. The order of the
two factors gives the orientation from zero to the common endpoint. -/
def overlapSeed (n m k : ℕ) : Equiv.Perm (Fin n) := (shiftedRev n m k * rev n k)^2

theorem overlapSeed_mem (n m k : ℕ) : overlapSeed n m k ∈ group n m k :=
  (group n m k).pow_mem ((group n m k).mul_mem (shiftedRev_mem n m k) (revK_mem n m k)) 2

/-- The seed sends zero to (n-m), then to (2(n-m)), then back to zero. -/
theorem overlapSeed_val {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (ht : m+k=n+1) (x : Fin n) :
    (overlapSeed n m k x).val =
      if x.val = 0 then n-m else if x.val = n-m then 2*(n-m)
      else if x.val = 2*(n-m) then 0 else x.val := by
  have hk' : k = n-m+1 := by omega
  have hF (y : Fin n) : (rev n k y).val =
      if y.val ≤ n-m then n-m-y.val else y.val := by
    rw [rev_val, min_eq_right (hkm.le.trans hmn.le)]
    simp [hk']
  have hG (y : Fin n) : (shiftedRev n m k y).val =
      if n-m ≤ y.val ∧ y.val ≤ 2*(n-m) then 3*(n-m)-y.val else y.val := by
    rw [shiftedRev_val hkm.le hmn.le, hk']
    split_ifs <;> omega
  simp only [overlapSeed, pow_two, mul_apply, hF, hG]
  split_ifs <;> omega

/-- The explicit seed and its entire action for the (t=1) case. -/
theorem t1_seed {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (ht : m+k=n+1) :
    ∃ (u w z : Fin n) (g : Equiv.Perm (Fin n)),
      u.val=0 ∧ w.val=n-m ∧ z.val=2*(n-m) ∧
        g ∈ group n m k ∧ g.IsThreeCycle ∧
        g u=w ∧ g w=z ∧ g z=u ∧ (∀ x, x≠u → x≠w → x≠z → g x=x) := by
  let u : Fin n := ⟨0, by omega⟩
  let w : Fin n := ⟨n-m, by omega⟩
  let z : Fin n := ⟨2*(n-m), by omega⟩
  let g := overlapSeed n m k
  have ha : 0 < n-m := by omega
  have huw : u ≠ w := by
    intro h
    have hh := congrArg Fin.val h
    dsimp only [u,w] at hh
    omega
  have hwz : w ≠ z := by
    intro h
    have hh := congrArg Fin.val h
    dsimp only [w,z] at hh
    omega
  have huz : u ≠ z := by
    intro h
    have hh := congrArg Fin.val h
    dsimp only [u,z] at hh
    omega
  have h₀ : g u = w := by
    apply Fin.ext
    change (overlapSeed n m k u).val = n-m
    simp [overlapSeed_val hk hkm hmn ht, u]
  have h₁ : g w = z := by
    apply Fin.ext
    change (overlapSeed n m k w).val = 2*(n-m)
    simp [overlapSeed_val hk hkm hmn ht, w, ha.ne']
  have h₂ : g z = u := by
    apply Fin.ext
    change (overlapSeed n m k z).val = 0
    simp [overlapSeed_val hk hkm hmn ht, z,
      show 2*(n-m) ≠ 0 by omega, show 2*(n-m) ≠ n-m by omega]
  have hfix (x : Fin n) (xu : x≠u) (xw : x≠w) (xz : x≠z) : g x = x := by
    apply Fin.ext
    change (overlapSeed n m k x).val = x.val
    simp [overlapSeed_val hk hkm hmn ht,
      show x.val ≠ 0 from fun h => xu (Fin.ext h),
      show x.val ≠ n-m from fun h => xw (Fin.ext h),
      show x.val ≠ 2*(n-m) from fun h => xz (Fin.ext h)]
  have hswap : g = swap u w * swap w z := by
    ext x
    rw [mul_apply]
    by_cases hx₀ : x = u
    · subst x
      rw [h₀, swap_apply_of_ne_of_ne huw huz, swap_apply_left]
    by_cases hx₁ : x = w
    · subst x
      rw [h₁, swap_apply_left, swap_apply_of_ne_of_ne huz.symm hwz.symm]
    by_cases hx₂ : x = z
    · subst x
      rw [h₂, swap_apply_right, swap_apply_right]
    rw [hfix x hx₀ hx₁ hx₂, swap_apply_of_ne_of_ne hx₁ hx₂, swap_apply_of_ne_of_ne hx₀ hx₁]
  have hcycle : g.IsThreeCycle := by
    rw [hswap, swap_comm u w]
    exact isThreeCycle_swap_mul_swap_same huw.symm hwz huz
  exact ⟨u,w,z,g,rfl,rfl,rfl,overlapSeed_mem n m k,hcycle,h₀,h₁,h₂,hfix⟩

#print axioms shiftedRev_val
#print axioms overlapSeed_val
#print axioms t1_seed

end KiwiLean.Wave16_2
