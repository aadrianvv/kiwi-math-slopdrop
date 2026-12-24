import KiwiLean.S0047.CriticalHookLRBlock
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-! Exact integral dual coordinates for the genuine disjoint Young subgroup.
Both factors are arbitrary irreducibles, not row or column tests. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open TauCeti Finset Equiv Equiv.Perm CriticalHook
open scoped Classical

theorem block_multiplicity {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r)) :
    (∑g:Perm (Fin k),∑h:Perm (Fin r),spechtChar a g*spechtChar b h*spechtChar z (finSumPerm g h))=
        k.factorial*r.factorial*(lrCount a b z:ℤ):=by
  let G:=Perm (Fin k) × Perm (Fin r)
  let I:=Nat.Partition k × Nat.Partition r
  let W (p:I):ℤ:=lrCount p.1 p.2 z
  let A (p:Nat.Partition k) (g:Perm (Fin k)):=spechtChar a g*spechtChar p g
  let B (p:Nat.Partition r) (h:Perm (Fin r)):=spechtChar b h*spechtChar p h
  have E (g:Perm (Fin k)) (h:Perm (Fin r)) :
    spechtChar a g*spechtChar b h*spechtChar z (finSumPerm g h)=
      ∑p:I,W p*(A p.1 g*B p.2 h):=by
    simp only [block_character_lr,I,Fintype.sum_prod_type,Finset.mul_sum,W,A,B]
    apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;ring
  calc
    _ = ∑u:G,∑p:I,W p*(A p.1 u.1*B p.2 u.2) :=by
      rw [Fintype.sum_prod_type];apply sum_congr rfl;intro g _;apply sum_congr rfl;intro h _;exact E g h
    _ = ∑p:I,W p*((∑g,A p.1 g)*(∑h,B p.2 h)) :=by
      rw [sum_comm];apply sum_congr rfl;intro p _
      rw [←mul_sum,Fintype.sum_prod_type]
      simp only [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ :=by
      simp only [I,Fintype.sum_prod_type,W,A,B,sum_perm_spechtChar_mul_spechtChar]
      simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true]
      ring
#print axioms block_multiplicity
end
end KiwiLean.S0047.ColumnLR
