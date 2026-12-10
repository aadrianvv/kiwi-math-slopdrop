module

public import KiwiLean.Wave16_2Core
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Basic

/-! The two forward shifts in the bulk prefix-reversal regime act transitively
when their increments are coprime. -/

@[expose] public section
namespace KiwiLean.Wave16_2

private theorem forward_pow_val {n a : ℕ} {P : Equiv.Perm (Fin n)}
    (hP : ∀ i : Fin n, i.val+a<n → (P i).val=i.val+a) (x : Fin n) (j : ℕ)
    (hj : x.val+j*a<n) : ((P^j) x).val=x.val+j*a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at hj
    have hstep : ((P^j) x).val+a<n := by rw [ih (by omega)]; omega
    rw [pow_succ', Equiv.Perm.mul_apply, hP _ hstep, ih (by omega), Nat.succ_mul]
    omega

private theorem residue_multiples_surjective {a b : ℕ} (ha : 0<a) (hcop : Nat.Coprime a b) :
    Function.Surjective (fun j : Fin a => (⟨(j.val*b)%a,Nat.mod_lt _ ha⟩ : Fin a)) := by
  apply Finite.surjective_of_injective
  intro i j h
  have hm : i.val*b ≡ j.val*b [MOD a] := congrArg Fin.val h
  have h' : i.val ≡ j.val [MOD a] := Nat.ModEq.cancel_right_of_coprime hcop hm
  exact Fin.ext (by
    change i.val%a=j.val%a at h'
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h')

/-- A subgroup containing two permitted forward shifts is transitive when
the step sizes are coprime and their sum fits in the interval. The permutations
may act arbitrarily away from their forward-shift domains. -/
theorem transitive_of_two_shifts {n a b : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (ha : 0<a) (hab : a+b≤n) (hcop : Nat.Coprime a b)
    {P Q : Equiv.Perm (Fin n)} (hP : P∈G) (hQ : Q∈G)
    (shiftP : ∀ i : Fin n, i.val+a<n → (P i).val=i.val+a)
    (shiftQ : ∀ i : Fin n, i.val+b<n → (Q i).val=i.val+b) :
    MulAction.IsPretransitive G (Fin n) := by
  let point (u : ℕ) : Fin n := ⟨u%a,(Nat.mod_lt _ ha).trans_le (by omega)⟩
  have hreach (x : Fin n) : (P^(x.val/a)) (point x.val) = x := by
    have hdecomp : x.val % a + (x.val/a)*a = x.val := by
      simpa only [Nat.mul_comm] using Nat.mod_add_div x.val a
    have hlt : (point x.val).val+(x.val/a)*a<n := by simpa only [point, hdecomp] using x.isLt
    apply Fin.ext
    rw [forward_pow_val shiftP _ _ hlt]
    exact hdecomp
  have hres (j : ℕ) : ∃ p ∈ G, p (point 0) = point (j*b) := by
    induction j with
    | zero => exact ⟨1,G.one_mem,by simp⟩
    | succ j ih =>
      obtain ⟨p,hp,hp₀⟩ := ih
      let y := Q (point (j*b))
      have hr : (point (j*b)).val<a := Nat.mod_lt _ ha
      have hy : y.val=(j*b)%a+b := shiftQ _ (by omega)
      have hyres : point y.val=point ((j+1)*b) := by
        apply Fin.ext
        change y.val%a=((j+1)*b)%a
        rw [hy, Nat.succ_mul, Nat.mod_add_mod]
      have hback : ((P^(y.val/a))⁻¹) y = point y.val := by
        exact (Equiv.symm_apply_eq _).mpr (hreach y).symm
      refine ⟨(P^(y.val/a))⁻¹ * Q * p, G.mul_mem (G.mul_mem (G.inv_mem (G.pow_mem hP _)) hQ) hp, ?_⟩
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hp₀]
      exact hback.trans hyres
  refine (MulAction.isPretransitive_iff_base (point 0)).mpr ?_
  intro x
  obtain ⟨j,hj⟩ := residue_multiples_surjective ha hcop ⟨x.val%a,Nat.mod_lt _ ha⟩
  have hjv : (j.val*b)%a = x.val%a := congrArg Fin.val hj
  have hj' : point (j.val*b)=point x.val := Fin.ext hjv
  obtain ⟨p,hp,hp₀⟩ := hres j.val
  refine ⟨⟨P^(x.val/a)*p,G.mul_mem (G.pow_mem hP _) hp⟩,?_⟩
  change (P^(x.val/a)*p) (point 0) = x
  rw [Equiv.Perm.mul_apply, hp₀, hj']
  exact hreach x

/-- The composite of the full reversal and a prefix reversal is a forward
shift on the prefix and the full reversal on its complement. -/
theorem forward_product_val {n m : ℕ} (hm : m ≤ n) (x : Fin n) :
    ((rev n n * rev n m) x).val =
      if x.val < m then x.val+(n-m) else n-1-x.val := by
  rw [Equiv.Perm.mul_apply, rev_val, min_self, ite_eq_left (rev n m x).isLt,
    rev_val, min_eq_right hm]
  split_ifs <;> omega

private theorem bulk_pretransitive_of_mem {n m k : ℕ} (hm : m < n) (hk : k < n)
    (hbulk : n ≤ m+k) (hcop : Nat.Coprime (n-m) (n-k))
    (G : Subgroup (Equiv.Perm (Fin n)))
    (hP : rev n n * rev n m ∈ G) (hQ : rev n n * rev n k ∈ G) :
    MulAction.IsPretransitive G (Fin n) := by
  apply transitive_of_two_shifts G (by omega : 0 < n-m) (by omega) hcop hP hQ
  · intro x hx
    rw [forward_product_val hm.le, ite_eq_left (by omega)]
  · intro x hx
    rw [forward_product_val hk.le, ite_eq_left (by omega)]

/-- The two products already act transitively, before adjoining any
individual prefix reversal. -/
theorem bulk_pair_pretransitive {n m k : ℕ} (hm : m < n) (hk : k < n)
    (hbulk : n ≤ m+k) (hcop : Nat.Coprime (n-m) (n-k)) :
    MulAction.IsPretransitive
      (Subgroup.closure ({rev n n * rev n m, rev n n * rev n k} : Set (Equiv.Perm (Fin n))))
      (Fin n) :=
  bulk_pretransitive_of_mem hm hk hbulk hcop _
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

theorem bulk_pair_transitive {n m k : ℕ} (hm : m < n) (hk : k < n)
    (hbulk : n ≤ m+k) (hcop : Nat.Coprime (n-m) (n-k)) (x y : Fin n) :
    ∃ g ∈ Subgroup.closure ({rev n n * rev n m, rev n n * rev n k} : Set (Equiv.Perm (Fin n))),
      g x = y := by
  obtain ⟨g,hg⟩ := (bulk_pair_pretransitive hm hk hbulk hcop).exists_smul_eq x y
  exact ⟨g.val,g.property,hg⟩

theorem bulk_pretransitive {n m k : ℕ} (hm : m < n) (hk : k < n)
    (hbulk : n ≤ m+k) (hcop : Nat.Coprime (n-m) (n-k)) :
    MulAction.IsPretransitive (group n m k) (Fin n) :=
  bulk_pretransitive_of_mem hm hk hbulk hcop _
    ((group n m k).mul_mem (revN_mem n m k) (revM_mem n m k))
    ((group n m k).mul_mem (revN_mem n m k) (revK_mem n m k))

#print axioms transitive_of_two_shifts
#print axioms bulk_pair_transitive
#print axioms bulk_pretransitive

end KiwiLean.Wave16_2
