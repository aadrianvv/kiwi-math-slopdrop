module

public import KiwiLean.Wave16_2Bulk
public import KiwiLean.Wave16_2Parity
public import Mathlib.GroupTheory.GroupAction.Jordan

/-! The full-overlap boundary has a directly constructed three-cycle. Its
translates rule out every nontrivial invariant partition when the degree is odd. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv.Perm MulAction

private theorem shift_val {n : ℕ} {U : Equiv.Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) :
    (U x).val = if x.val+1<n then x.val+1 else 0 := by
  rw [hU]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x.val+1=n from by have := x.isLt; omega, Nat.mod_self]

private theorem inv_shift_val {n : ℕ} {U : Equiv.Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) :
    (U⁻¹ x).val = if x.val=0 then n-1 else x.val-1 := by
  let y : Fin n := U⁻¹ x
  have hx : U y=x := U.apply_symm_apply x
  have hy := shift_val hU y
  rw [hx] at hy
  change y.val=_
  have hlt := y.isLt
  split_ifs at hy <;> split_ifs <;> omega

private theorem shift_pow_val {n : ℕ} {U : Equiv.Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) (j : ℕ) :
    ((U^j) x).val=(x.val+j)%n := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hU, ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem prefix_val {n k : ℕ} (hk : k ≤ n) (x : Fin n) :
    (rev n k x).val = if x.val<k then k-1-x.val else x.val := by
  rw [rev_val, min_eq_right hk]

private def localCycle {n : ℕ} (U : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  U * rev n k * U⁻¹ * rev n k

private theorem localCycle_val {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n)
    {U : Equiv.Perm (Fin n)} (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) :
    (localCycle U k x).val =
      if x.val+1<k then x.val+2 else if x.val=k-1 then 0 else if x.val=k then 1 else x.val := by
  have hx := x.isLt
  simp only [localCycle, Equiv.Perm.mul_apply, shift_val hU, inv_shift_val hU, prefix_val (by omega : k≤n)]
  split_ifs <;> omega

private theorem inv_localCycle_val {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n)
    {U : Equiv.Perm (Fin n)} (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) :
    ((localCycle U k)⁻¹ x).val =
      if x.val=0 then k-1 else if x.val=1 then k else if x.val≤k then x.val-2 else x.val := by
  let y : Fin n := (localCycle U k)⁻¹ x
  have hx : localCycle U k y=x := (localCycle U k).apply_symm_apply x
  have hy := localCycle_val hk hn hU y
  rw [hx] at hy
  change y.val=_
  split_ifs at hy <;> split_ifs <;> omega

private def shortCycle {n : ℕ} (U : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  U * localCycle U k * U⁻¹ * (localCycle U k)⁻¹

private theorem shortCycle_val {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n)
    {U : Equiv.Perm (Fin n)} (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) (x : Fin n) :
    (shortCycle U k x).val =
      if x.val=0 then k+1 else if x.val=k+1 then 2 else if x.val=2 then 0 else x.val := by
  have hx := x.isLt
  simp only [shortCycle, Equiv.Perm.mul_apply, shift_val hU, inv_shift_val hU,
    localCycle_val hk hn hU, inv_localCycle_val hk hn hU]
  split_ifs <;> omega

private theorem shortCycle_mem {n k : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    {U : Equiv.Perm (Fin n)} (hU : U∈G) (hk : rev n k ∈ G) :
    shortCycle U k ∈ G := by
  have hC : localCycle U k∈G := G.mul_mem (G.mul_mem (G.mul_mem hU hk) (G.inv_mem hU)) hk
  exact G.mul_mem (G.mul_mem (G.mul_mem hU hC) (G.inv_mem hU)) (G.inv_mem hC)

private theorem shortCycle_isThreeCycle {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n)
    {U : Equiv.Perm (Fin n)} (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) :
    IsThreeCycle (shortCycle U k) := by
  let z : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  let u : Fin n := ⟨k+1,hn⟩
  have hs : (shortCycle U k).support = {z,t,u} := by
    ext x
    simp only [mem_support, Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff, z,t,u,
      shortCycle_val hk hn hU]
    split_ifs <;> omega
  have hzt : z ≠ t := by simp [Fin.ext_iff,z,t]
  have hzu : z ≠ u := by simp only [ne_eq,Fin.ext_iff,z,u]; omega
  have htu : t ≠ u := by simp only [ne_eq,Fin.ext_iff,t,u]; omega
  rw [← card_support_eq_three_iff, hs]
  simp [hzt,hzu,htu]

private theorem partition_through_powers {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {r : Setoid X} (hr : InvariantPartition G r) {V : Equiv.Perm X} (hV : V∈G)
    {z : X} (hz : r.r z (V z)) (j : ℕ) : r.r z ((V^j) z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact r.trans ih (hr _ (G.pow_mem hV _) _ _ hz)

private theorem preprimitive_of_shortCycle {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n)
    (hOdd : Odd n) (G : Subgroup (Equiv.Perm (Fin n)))
    {U : Equiv.Perm (Fin n)} (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n)
    (hUG : U∈G) (hRG : rev n k∈G) :
    IsPreprimitive G (Fin n) := by
  let z : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  let u : Fin n := ⟨k+1,hn⟩
  let C := shortCycle U k
  have hCG : C∈G := shortCycle_mem G hUG hRG
  have hCz : C z = u := by
    apply Fin.ext
    simp only [C,shortCycle_val hk hn hU,z,u,ite_true]
  have hCu : C u = t := by
    apply Fin.ext
    rw [show C = shortCycle U k from rfl, shortCycle_val hk hn hU]
    change (if k+1=0 then k+1 else if k+1=k+1 then 2 else if k+1=2 then 0 else k+1) = 2
    simp
  have hfix {x : Fin n} (hz : x ≠ z) (ht : x ≠ t) (hu : x ≠ u) : C x = x := by
    apply Fin.ext
    simp only [ne_eq,Fin.ext_iff,z,t,u] at hz ht hu
    simp only [C,shortCycle_val hk hn hU,ite_eq_right hz,ite_eq_right ht,ite_eq_right hu]
  have hpoint (x : Fin n) : (U^x.val) z = x := by
    apply Fin.ext
    rw [shift_pow_val hU]
    simpa only [z, Nat.zero_add] using Nat.mod_eq_of_lt x.isLt
  have htrans : IsPretransitive G (Fin n) := (isPretransitive_iff_base z).mpr
    (fun x => ⟨⟨U^x.val,G.pow_mem hUG _⟩,hpoint x⟩)
  apply preprimitive_of_partition_rigidity G htrans
  intro r hr
  by_cases hzt : r.r z t
  · right
    have ht : (U^2) z = t := by
      apply Fin.ext
      rw [shift_pow_val hU]
      change (0+2)%n = 2
      exact Nat.mod_eq_of_lt (by omega)
    have hstep : r.r z (U z) := by
      obtain ⟨j,hj⟩ := hOdd
      have hj' : 2*(j+1)=n+1 := by omega
      have he : ((U^2)^(j+1)) z = U z := by
        apply Fin.ext
        rw [← pow_mul, shift_pow_val hU, hU, hj']
        change (0+(n+1))%n=(0+1)%n
        simp
      rw [← he]
      exact partition_through_powers hr (G.pow_mem hUG 2) (ht ▸ hzt) (j+1)
    have hfull (x : Fin n) : r.r z x := (hpoint x) ▸ partition_through_powers hr hUG hstep x.val
    exact fun x y => r.trans (r.symm (hfull x)) (hfull y)
  · left
    have hzu : ¬ r.r z u := by
      intro h
      have hu := hr C hCG z u h
      rw [hCz,hCu] at hu
      exact hzt (r.trans h hu)
    have hsingle (x : Fin n) (hx : r.r z x) : x=z := by
      by_contra hne
      have hxt : x≠t := fun he => hzt (he ▸ hx)
      have hxu : x≠u := fun he => hzu (he ▸ hx)
      have hh := hr C hCG z x hx
      rw [hCz,hfix hne hxt hxu] at hh
      exact hzu (r.trans hx (r.symm hh))
    intro x y hxy
    have hx : ((U^x.val)⁻¹) x = z := (Equiv.symm_apply_eq _).mpr (hpoint x).symm
    have hh := hr _ (G.inv_mem (G.pow_mem hUG x.val)) x y hxy
    rw [hx] at hh
    have hy : y=(U^x.val) z := (Equiv.symm_apply_eq _).mp (hsingle _ hh)
    exact (hy.trans (hpoint x)).symm

/-- An odd-degree group containing the unit shift and a reversal that leaves
at least two positions outside its prefix contains the alternating group. -/
theorem alternating_of_full_shift {n k : ℕ} (hk : 2 ≤ k) (hn : k+1<n) (hOdd : Odd n)
    (G : Subgroup (Equiv.Perm (Fin n))) {U : Equiv.Perm (Fin n)}
    (hUG : U ∈ G) (hRG : rev n k ∈ G)
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) :
    alternatingGroup (Fin n) ≤ G :=
  alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (preprimitive_of_shortCycle hk hn hOdd G hU hUG hRG)
    (shortCycle_isThreeCycle hk hn hU) (shortCycle_mem G hUG hRG)

/-- On the zero-overlap boundary, the unit shift and a proper prefix reversal
already force the alternating group. -/
theorem zero_alternating_of_shift {n m k : ℕ} (hk : 2 ≤ k) (hn : k+1<n) (hOdd : Odd n)
    {U : Equiv.Perm (Fin n)} (hUG : U ∈ group n m k)
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) :
    alternatingGroup (Fin n) ≤ group n m k :=
  alternating_of_full_shift hk hn hOdd _ hUG (revK_mem n m k) hU

/-- If the second longest reversal omits one position, its product with
the full reversal is the unit shift. -/
theorem penultimate_alternating {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (ha : n-m=1) (hOdd : Odd n) : alternatingGroup (Fin n) ≤ group n m k := by
  let U := rev n n * rev n m
  have hUG : U ∈ group n m k := (group n m k).mul_mem (revN_mem n m k) (revM_mem n m k)
  apply zero_alternating_of_shift hk (by omega) hOdd hUG
  intro x
  rw [show U = rev n n * rev n m from rfl, forward_product_val hm.le, ha]
  have hx := x.isLt
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega : x.val+1<n)]
  · rw [show x.val+1=n by omega, Nat.mod_self, show n-1-x.val=0 by omega]

/-- With the unit shift supplied, an odd reversal is exactly the remaining
condition for the full symmetric group on the zero-overlap boundary. -/
theorem zero_top_iff_oddGenerator_of_shift {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (hOdd : Odd n) {U : Equiv.Perm (Fin n)} (hUG : U ∈ group n m k)
    (hU : ∀ x : Fin n, (U x).val=(x.val+1)%n) :
    group n m k = ⊤ ↔ oddGenerator n m k :=
  top_iff_oddGenerator_of_alt hk hkm hm (zero_alternating_of_shift hk (by omega) hOdd hUG hU)

/-- The coprime commutator on the zero-overlap boundary supplies the unit
shift on all positions. The odd-generator criterion then decides generation. -/
theorem zero_top_iff_oddGenerator {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (hzero : n = m+k) (hcop : Nat.Coprime (n-m) (n-k)) (hOdd : Odd n) :
    group n m k = ⊤ ↔ oddGenerator n m k := by
  have hs : (n-m)+(n-k)=n := by omega
  obtain ⟨U,hUG,hshift⟩ := exists_bulk_shift_one hm hkm hzero.le hcop (hs.symm ▸ hOdd)
  apply zero_top_iff_oddGenerator_of_shift hk hkm hm hOdd hUG
  intro x
  simpa only [hs,ite_eq_left x.isLt] using hshift x

#print axioms zero_alternating_of_shift
#print axioms zero_top_iff_oddGenerator
#print axioms penultimate_alternating

end KiwiLean.Wave16_2
