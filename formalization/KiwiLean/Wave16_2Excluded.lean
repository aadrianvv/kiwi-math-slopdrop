module
public import KiwiLean.Wave16_2Parity

/-! Necessary conditions, with the source of every literature input identified. -/
@[expose] public section
namespace KiwiLean.Wave16_2

private def parityStab (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | ∀ x y, (p x).val%2 = (p y).val%2 ↔ x.val%2=y.val%2}
  one_mem' := by simp
  mul_mem' := by rintro p q hp hq x y; exact (hp _ _).trans (hq _ _)
  inv_mem' := by
    rintro p hp x y
    have h := hp (p⁻¹ x) (p⁻¹ y)
    simpa using h.symm

theorem even_even_excluded {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n)
    (hc : Nat.Coprime (n-m) (n-k)) (hn : ¬ Odd n) (ht : ¬ Odd (m+k-n)) (h : n ≤ m+k) :
    group n m k ≠ ⊤ := by
  have hne := Nat.not_odd_iff.mp hn
  have hte := Nat.not_odd_iff.mp ht
  have hodd : m%2=1 ∧ k%2=1 := by
    by_contra hnot
    have ha : 2 ∣ n-m := by omega
    have hb : 2 ∣ n-k := by omega
    have hh := Nat.dvd_gcd ha hb
    rw [hc.gcd_eq_one] at hh
    omega
  have hmem (s : ℕ) (hle : s ≤ n) (hs : s%2=1) : rev n s ∈ parityStab n := by
    intro x y
    rw [rev_val,rev_val,min_eq_right hle]
    split_ifs <;> omega
  have hfull : rev n n ∈ parityStab n := by
    intro x y
    simp only [rev_val,min_self,ite_eq_left x.isLt,ite_eq_left y.isLt]
    have := x.isLt
    have := y.isLt
    omega
  have hle : group n m k ≤ parityStab n := by
    rw [group,Subgroup.closure_le]
    simp [Set.insert_subset_iff,hfull,hmem m hmn.le hodd.1,hmem k (by omega) hodd.2]
  intro htop
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hm : Equiv.swap a b ∈ group n m k := htop ▸ Subgroup.mem_top _
  have hp := (hle hm : Equiv.swap a b ∈ parityStab n)
  have hbad := (hp a c).mpr (by change 0%2 = 2%2; decide)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by intro hc; have := congrArg Fin.val hc; simp [a,c] at this)
    (by intro hc; have := congrArg Fin.val hc; simp [b,c] at this)] at hbad
  change 1%2=2%2 at hbad
  omega

/-- Lei–Zhao–Zhu–Wu, Lemma 3.2 and Theorem 3.1. Their gcd obstruction
and the excluded lower triangle are prior results invoked by the proof packet. -/
structure PriorExclusions : Prop where
  coprime : ∀ {n m k}, 2 ≤ k → k < m → m < n → group n m k = ⊤ → Nat.Coprime (n-m) (n-k)
  triangle : ∀ {n m k}, 2 ≤ k → k < m → m < n → group n m k = ⊤ →
    n ≤ m+k ∨ (m+k+1=n ∧ Odd n)

#print axioms even_even_excluded
end KiwiLean.Wave16_2
