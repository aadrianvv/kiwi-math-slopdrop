module

public import KiwiLean.Wave16_2Transitive
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section
namespace KiwiLean.Wave16_2
open MulAction Equiv Equiv.Perm
open scoped Pointwise

private theorem block_mem_stabilizer {X : Type*} {G : Subgroup (Equiv.Perm X)}
    {B : Set X} (hb : IsBlock G B) {g : Equiv.Perm X} (hg : g ∈ G) {x : X}
    (hx : x ∈ B) (hy : g x ∈ B) : g ∈ stabilizer (Equiv.Perm X) B :=
  hb.smul_eq_of_mem (g := ⟨g,hg⟩) hx hy

private theorem perm_mem_image {X : Type*} {B : Set X} {p : Equiv.Perm X}
    (hp : p ∈ stabilizer (Equiv.Perm X) B) {i : X} (hi : i ∈ B) : p i ∈ B := by
  have h := Set.smul_mem_smul_set (a := p) hi
  rwa [mem_stabilizer_iff.mp hp] at h

private theorem high_in_block {n m : ℕ} (hm : m < n) {B : Set (Fin n)}
    (hp : rev n n * rev n m ∈ stabilizer (Equiv.Perm (Fin n)) B)
    (i : Fin n) (hi : i ∈ B) : ∃ y ∈ B, m ≤ y.val := by
  by_cases h : m ≤ i.val
  · exact ⟨i,hi,h⟩
  · exact high_in_block hm hp ((rev n n * rev n m) i) (perm_mem_image hp hi)
termination_by n-i.val
decreasing_by
  rw [forward_product_val hm.le,ite_eq_left (by omega : i.val < m)]
  have := i.isLt
  omega

/-- A non-singleton block containing zero must contain the diagonal
three-cycle and is then stabilized by each of the three reversals. -/
theorem diagonal_alt_of_seed {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (ht : m+k=n+1) (hc : Nat.Coprime (n-m) (n-k))
    {u w z : Fin n} (hu : u.val = 0) (hw : w.val = n-m) (hz : z.val = 2*(n-m))
    {C : Equiv.Perm (Fin n)} (hC : C ∈ group n m k) (hc3 : C.IsThreeCycle)
    (hcu : C u = w) (hcw : C w = z) (hcz : C z = u)
    (hfix : ∀ x, x ≠ u → x ≠ w → x ≠ z → C x = x) :
    alternatingGroup (Fin n) ≤ group n m k := by
  let G := group n m k
  have : IsPretransitive G (Fin n) := bulk_pretransitive hm (by omega) (by omega) hc
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (G := G) _ hc3 hC
  apply IsPreprimitive.of_isTrivialBlock_base (G:=G) u
  intro B hub hb
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  right
  have hx : ∃ x ∈ B, x ≠ u := by
    by_contra! h
    exact hsub (fun x hx y hy => (h x hx).trans (h y hy).symm)
  obtain ⟨x,hxb,hxu⟩ := hx
  let H := stabilizer (Equiv.Perm (Fin n)) B
  have hCH : C ∈ H := by
    by_cases hw' : x = w
    · exact block_mem_stabilizer hb hC hub (hcu ▸ (hw' ▸ hxb))
    by_cases hz' : x = z
    · exact block_mem_stabilizer hb hC hxb (by simpa [hz',hcz] using hub)
    exact block_mem_stabilizer hb hC hxb ((hfix x hxu hw' hz').symm ▸ hxb)
  have hwb : w ∈ B := hcu ▸ perm_mem_image hCH hub
  have hzb : z ∈ B := hcw ▸ perm_mem_image hCH hwb
  let P := rev n n * rev n m
  have hpu : P u = w := by
    apply Fin.ext
    rw [forward_product_val hm.le,hu,hw]
    simp [show 0 < m by omega]
  have hp : P ∈ H := block_mem_stabilizer hb
    (G.mul_mem (revN_mem n m k) (revM_mem n m k)) hub (hpu.symm ▸ hwb)
  obtain ⟨y,hy,hym⟩ := high_in_block hm hp u hub
  have hpy : P y = rev n n y := by
    apply Fin.ext
    rw [forward_product_val hm.le, rev_val, min_self]
    simp [y.isLt,not_lt.mpr hym]
  have hrn : rev n n ∈ H := block_mem_stabilizer hb (revN_mem n m k) hy
    (hpy ▸ perm_mem_image hp hy)
  have hrm : rev n m ∈ H := by
    simpa only [P, inv_mul_cancel_left] using H.mul_mem (H.inv_mem hrn) hp
  have hrk : rev n k ∈ H := by
    have hzz : rev n k z = z := by
      apply Fin.ext
      simp [rev_val,min_eq_right (by omega : k ≤ n),show ¬z.val < k by omega]
    exact block_mem_stabilizer hb (revK_mem n m k) hzb (hzz.symm ▸ hzb)
  have hGH : G ≤ H := by
    rw [show G = Subgroup.closure {rev n n,rev n m,rev n k} by rfl, Subgroup.closure_le]
    simp [Set.insert_subset_iff, hrn,hrm,hrk]
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G u y
  exact hg ▸ perm_mem_image (hGH g.prop) hub

#print axioms diagonal_alt_of_seed
end KiwiLean.Wave16_2
