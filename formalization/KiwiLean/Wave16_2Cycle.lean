module

public import KiwiLean.Wave16_2Core
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

/-! The boundary commutator and the two parity cycles it joins. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Equiv.Perm

private theorem full_prefix_val {n s : ℕ} (hs : s ≤ n) (x : Fin n) :
    ((rev n n * rev n s) x).val = if x.val < s then x.val+(n-s) else n-1-x.val := by
  rw [mul_apply, rev_val, min_self, ite_eq_left (rev n s x).isLt, rev_val, min_eq_right hs]
  split_ifs <;> omega

private theorem inv_full_prefix_val {n s : ℕ} (hs : s ≤ n) (x : Fin n) :
    ((rev n n * rev n s)⁻¹ x).val = if n-s ≤ x.val then x.val-(n-s) else n-1-x.val := by
  rw [mul_inv_rev, rev_inv, rev_inv, mul_apply, rev_val, min_eq_right hs, rev_val, min_self,
    ite_eq_left x.isLt]
  split_ifs <;> omega

private theorem boundary_comm_piece {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m)
    (hbound : m+k+1 = n) (x : Fin n) :
    (comm n m k x).val =
      if x.val < n-2*(n-m) then x.val+2*(n-m)
      else if x.val = n-2*(n-m) then n-m-1
      else if x.val = n-(n-m) then 2*(n-m)-1
      else x.val+(n-m)-(n-k) := by
  have hm : m ≤ n := by omega
  have hk' : k ≤ n := by omega
  have hx := x.isLt
  change ((rev n n * rev n m) ((rev n n * rev n k)
    ((rev n n * rev n m)⁻¹ ((rev n n * rev n k)⁻¹ x)))).val = _
  simp only [full_prefix_val hm, full_prefix_val hk', inv_full_prefix_val hm,
    inv_full_prefix_val hk']
  split_ifs <;> omega

/-- The boundary commutator is the `2a` shift modulo `n+1` except at the
predecessors of the two edges that join the parity cycles. -/
theorem boundary_comm_apply {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m)
    (hbound : m+k+1 = n) (x : Fin n) :
    (comm n m k x).val =
      if x.val = n-2*(n-m) then n-m-1
      else if x.val = n-(n-m) then 2*(n-m)-1
      else (x.val+2*(n-m)) % (n+1) := by
  have hx := x.isLt
  rw [boundary_comm_piece hk hkm hbound]
  by_cases h : x.val < n-2*(n-m)
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h]
    by_cases hs : x.val = n-2*(n-m)
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases ht : x.val = n-(n-m)
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega

private theorem reflect_val (n : ℕ) (x : Fin n) : (rev n n x).val = n-1-x.val := by
  rw [rev_val, min_self, ite_eq_left x.isLt]

private theorem boundary_reverse_edge {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m)
    (hbound : m+k+1 = n) (x : Fin n) :
    comm n m k (rev n n (comm n m k x)) = rev n n x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [boundary_comm_piece hk hkm hbound, reflect_val]
  split_ifs <;> omega

/-- The full reversal reverses the orientation of the boundary commutator. -/
theorem boundary_comm_reflection {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m)
    (hbound : m+k+1 = n) :
    rev n n * comm n m k * (rev n n)⁻¹ = (comm n m k)⁻¹ := by
  apply Equiv.ext
  intro x
  apply (comm n m k).injective
  simp only [mul_apply, coe_inv, boundary_reverse_edge hk hkm hbound, apply_symm_apply]

private theorem preserve_except_one {α : Type*} [Fintype α] (s : Perm α) (P : α → Prop) (a : α)
    (h : ∀ x, x ≠ a → (P (s x) ↔ P x)) : ∀ x, P (s x) ↔ P x := by
  classical
  let f (x : α) : ℕ := if P x then 1 else 0
  have hsum := Equiv.sum_comp s f
  have h₁ := Finset.sum_erase_add (s := Finset.univ) (f := fun x => f (s x)) (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add (s := Finset.univ) (f := f) (Finset.mem_univ a)
  have he : (∑ x ∈ Finset.univ.erase a, f (s x)) = ∑ x ∈ Finset.univ.erase a, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [f, h x (Finset.mem_erase.mp hx).1]
  intro x
  by_cases hx : x = a
  · subst x
    have hh : f (s a) = f a := by omega
    by_cases hsa : P (s a) <;> by_cases ha : P a <;> simp [f,hsa,ha] at hh ⊢
  · exact h x hx

private theorem rotate_pow_val {n : ℕ} (t : ℕ) (x : Fin (n+1)) :
    ((finRotate (n+1) ^ t) x).val = (x.val+t)%(n+1) := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ t ht =>
    rw [pow_succ', mul_apply, finRotate_apply, Fin.val_add, ht]
    have h : (1 : Fin (n+1)).val = 1%(n+1) := rfl
    rw [h, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem rotate_pow_self (n : ℕ) : finRotate (n+1) ^ (n+1) = 1 := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [rotate_pow_val, one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private theorem double_rotate_reaches {n : ℕ} (hn : n % 2 = 1) (u v : Fin (n+1))
    (hpar : u.val % 2 = v.val % 2) : ∃ t : ℕ, ((finRotate (n+1)^2)^t) u = v := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h : u.val ≤ v.val
  · refine ⟨(v.val-u.val)/2, ?_⟩
    rw [← pow_mul]
    apply Fin.ext
    rw [rotate_pow_val, show u.val+2*((v.val-u.val)/2) = v.val by omega,
      Nat.mod_eq_of_lt v.isLt]
  · refine ⟨(n+1+v.val-u.val)/2, ?_⟩
    rw [← pow_mul]
    apply Fin.ext
    rw [rotate_pow_val, show u.val+2*((n+1+v.val-u.val)/2) = v.val+(n+1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

private theorem mod_single_wrap {x n d : ℕ} (hx : x < n) (hd : d < n) :
    (x+d)%n = if x+d<n then x+d else x+d-n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- On the coprime odd boundary the commutator acts transitively on all
positions, including both parity classes of the auxiliary `(n+1)`-cycle. -/
theorem boundary_comm_isCycleOn {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m)
    (hbound : m+k+1 = n) (hodd : Odd n) (hgcd : Nat.Coprime (n-m) (n-k)) :
    (comm n m k).IsCycleOn Set.univ := by
  classical
  obtain ⟨w, hw⟩ := hodd
  have hn : n % 2 = 1 := by omega
  let a := n-m
  let b := n-k
  have hab : a+b=n+1 := by dsimp [a,b]; omega
  have ha : 3 ≤ a := by dsimp [a]; omega
  have hlt : a < b := by dsimp [a,b]; omega
  have hcop : a.Coprime b := hgcd
  have hao : a%2=1 := by
    by_contra hf
    have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have hdb : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have hh := Nat.dvd_gcd hda hdb
    change Nat.gcd a b = 1 at hcop
    rw [hcop] at hh
    exact (by decide : ¬2∣1) hh
  let D := comm n m k
  let S := finRotate (n+1)^(2*a)
  let o : Fin (n+1) := ⟨n-2*a, by omega⟩
  let e : Fin (n+1) := ⟨n-a, by omega⟩
  let u : Fin n := ⟨a-1, by omega⟩
  let v : Fin n := ⟨2*a-1, by omega⟩
  let cut (x : Fin (n+1)) : Fin n := if h : x.val<n then ⟨x.val,h⟩ else v
  let P (x : Fin (n+1)) : Prop := D.SameCycle u (cut x)
  have ho : o.val%2=1 := by dsimp only [o]; omega
  have he : e.val%2=0 := by dsimp only [e]; omega
  have hu : u.val%2=0 := by dsimp only [u]; omega
  have hv : v.val%2=1 := by dsimp only [v]; omega
  have step (x : Fin (n+1)) : (S x).val =
      if x.val+2*a<n+1 then x.val+2*a else x.val+2*a-(n+1) := by
    dsimp only [S]
    rw [rotate_pow_val, mod_single_wrap x.isLt (by omega)]
  have par (x : Fin (n+1)) : (S x).val%2 = x.val%2 := by
    rw [step]
    split_ifs <;> omega
  have cutCast (x : Fin n) : cut x.castSucc = x := by
    simp [cut, x.isLt]
  have cutStep (x : Fin (n+1)) (hx : x.val<n) (hxo : x≠o) (hxe : x≠e) :
      cut (S x) = D (cut x) := by
    have hneO : x.val ≠ n-2*(n-m) := fun h => hxo (Fin.ext h)
    have hneE : x.val ≠ n-(n-m) := fun h => hxe (Fin.ext h)
    have hs : (S x).val < n := by
      rw [step]
      split_ifs <;> omega
    have hstep : (S x).val = (x.val+2*a)%(n+1) := rotate_pow_val ..
    apply Fin.ext
    simp only [cut, dite_eq_left hx, dite_eq_left hs, D, boundary_comm_apply hk hkm hbound,
      hneO, hneE, ite_false]
    exact hstep
  have hnormal (x : Fin (n+1)) (hxo : x ≠ o) (hxe : x ≠ e) : P (S x) ↔ P x := by
    by_cases hx : x.val<n
    · dsimp only [P]
      rw [cutStep x hx hxo hxe, sameCycle_apply_right]
    · have hxn : x.val=n := by have := x.isLt; omega
      have hSv : (S x).val = v.val := by
        rw [step, hxn, ite_eq_right (by omega)]
        dsimp only [v]
        omega
      have hSlt : (S x).val<n := hSv ▸ v.isLt
      have hh : cut (S x) = cut x := by
        apply Fin.ext
        simpa only [cut, dite_eq_left hSlt, dite_eq_right hx] using hSv
      exact iff_of_eq (congrArg (D.SameCycle u) hh)
  have hca : a.Coprime (n+1) := by
    rw [← hab, Nat.add_comm a b, Nat.coprime_add_self_right]
    exact hcop
  have horder : orderOf (finRotate (n+1)^2) ∣ n+1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, Nat.mul_comm 2 (n+1), pow_mul, rotate_pow_self, one_pow]
  obtain ⟨q, hq⟩ := exists_pow_eq_self_of_coprime (hca.coprime_dvd_right horder)
  have hq' : S^q = finRotate (n+1)^2 := by
    dsimp only [S]
    rw [pow_mul]
    exact hq
  have parity_constant (x y : Fin (n+1)) (hxy : x.val%2=y.val%2) : P x ↔ P y := by
    let r := x.val%2
    let bad : Fin (n+1) := if r=0 then e else o
    let B (z : Fin (n+1)) : Prop := z.val%2=r ∧ P z
    have inv : ∀ z, B (S z) ↔ B z := preserve_except_one S B bad (by
      intro z hz
      dsimp only [B]
      rw [par]
      by_cases hzpar : z.val%2=r
      · have hzo : z ≠ o := by
          intro hzo
          have hr : r≠0 := by rw [← hzpar,hzo,ho]; decide
          exact hz (by simp only [bad, ite_eq_right hr, hzo])
        have hze : z ≠ e := by
          intro hze
          have hr : r=0 := by rw [← hzpar,hze,he]
          exact hz (by simp only [bad, ite_eq_left hr, hze])
        exact and_congr_right (fun _ => hnormal z hzo hze)
      · simp [hzpar])
    have iter (t : ℕ) (z : Fin (n+1)) : B ((S^t) z) ↔ B z := by
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', mul_apply, inv, ih]
    obtain ⟨t, ht⟩ := double_rotate_reaches hn x y hxy
    rw [← hq', ← pow_mul] at ht
    have hh := iter (q*t) x
    rw [ht] at hh
    simpa [B,r,hxy] using hh.symm
  have hPu : P u.castSucc := by
    change D.SameCycle u (cut u.castSucc)
    rw [cutCast]
  have hPe : P e := (parity_constant u.castSucc e (hu.trans he.symm)).mp hPu
  have hjump : D (cut e) = v := by
    have hel : e.val<n := by dsimp only [e]; omega
    have hech : e.val ≠ n-2*(n-m) := by dsimp only [e,a]; omega
    apply Fin.ext
    simp only [cut, dite_eq_left hel, D, boundary_comm_apply hk hkm hbound, hech, ite_false]
    rw [ite_eq_left rfl]
  have hPv : P v.castSucc := by
    change D.SameCycle u (cut v.castSucc)
    rw [cutCast, ← hjump, sameCycle_apply_right]
    exact hPe
  have hall (x : Fin n) : D.SameCycle u x := by
    have hp : P x.castSucc := by
      by_cases hx : x.val%2=0
      · exact (parity_constant u.castSucc x.castSucc (hu.trans hx.symm)).mp hPu
      · have hx' : x.val%2=1 := by omega
        exact (parity_constant v.castSucc x.castSucc (hv.trans hx'.symm)).mp hPv
    change D.SameCycle u (cut x.castSucc) at hp
    rwa [cutCast] at hp
  exact ⟨D.bijOn (by simp), fun x _ y _ => (hall x).symm.trans (hall y)⟩


#print axioms boundary_comm_isCycleOn
#print axioms boundary_comm_apply
#print axioms boundary_comm_reflection

end KiwiLean.Wave16_2
