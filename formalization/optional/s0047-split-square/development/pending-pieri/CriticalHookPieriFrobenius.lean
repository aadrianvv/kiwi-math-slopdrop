import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-! Character-level horizontal Pieri for all irreducibles, using the explicit
integral finite-alphabet Frobenius characteristic: average on a true Young
subgroup, not an abstract tensor-product occurrence predicate. -/
namespace KiwiLean.S0047.CriticalHook
open TauCeti MvPolynomial Finset Equiv Equiv.Perm
noncomputable section
open scoped Classical

lemma power_sum_block_coordinates {σ : Type*} [Fintype σ] {n:ℕ} (g : Perm (Fin n)) :
    psumPart σ ℤ g.partition=∑q:Nat.Partition n,spechtChar q g • schurPoly σ ℤ q := by
  let k := (partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have w : ConjClasses.mk g=partitionEquivConjClasses n k :=
    ((partitionEquivConjClasses n).apply_symm_apply _).symm
  rw [←psumPart_eq_psumPart_partition ℤ w,psumPart_eq_sum_spechtCharValue_smul_schurPoly]
  exact sum_congr rfl fun q _=>congrArg (· • schurPoly σ ℤ q) (spechtCharValue_eq_spechtChar q k w)

lemma power_sum_unweighted {σ : Type*} [Fintype σ] (r:ℕ) :
    (∑g : Perm (Fin r), psumPart σ ℤ g.partition)=r.factorial • hsymm σ ℤ r := by
  have fix (g:Perm (Fin r)) (c:Fin r→Unit) :
      c ∘ ⇑g=c ∧ ∀i:Unit, #{a | c a=i}=r := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    intro i
    have H (a:Fin r) : c a=i := Subsingleton.elim _ _
    simp [H]
  have E := sum_card_smul_psumPart_partition (σ:=σ) (α:=Fin r) ℤ (fun _:Unit=>r) (by simp)
  simpa [fix] using E

theorem finite_block_pieri {k r : ℕ} (ν:Nat.Partition k) (q₀:Nat.Partition (k+r)) :
    (∑a:Perm (Fin k),∑b:Perm (Fin r),spechtChar ν a * spechtChar q₀ (finSumPerm a b))=
      if (YoungDiagram.ofPartition q₀).InterlacedBy (YoungDiagram.ofPartition ν)
      then (k.factorial:ℤ)*r.factorial else 0 := by
  let σ:=Fin (k+r)
  let c (q:Nat.Partition (k+r)):=∑a:Perm (Fin k),∑b:Perm (Fin r),spechtChar ν a*spechtChar q (finSumPerm a b)
  let d (q:Nat.Partition (k+r)) : ℤ := if (YoungDiagram.ofPartition q).InterlacedBy (YoungDiagram.ofPartition ν)
      then (k.factorial:ℤ)*r.factorial else 0
  let P (a:Perm (Fin k)) (b:Perm (Fin r)):=psumPart σ ℤ (finSumPerm a b).partition
  have expand : (∑a:Perm (Fin k),∑b:Perm (Fin r),spechtChar ν a • P a b)=
       ∑q:Nat.Partition (k+r),c q • schurPoly σ ℤ q := by
    have one (a:Perm (Fin k)) : (∑b:Perm (Fin r),spechtChar ν a • P a b)=
       ∑q:Nat.Partition (k+r), (∑b:Perm (Fin r),spechtChar ν a*spechtChar q (finSumPerm a b)) • schurPoly σ ℤ q := by
      simp only [P,power_sum_block_coordinates,Finset.smul_sum,mul_smul,Finset.sum_smul]
      rw [Finset.sum_comm]
    simp_rw [one]
    rw [Finset.sum_comm]
    simp only [c,Finset.sum_smul]
  have factor : (∑a:Perm (Fin k),∑b:Perm (Fin r),spechtChar ν a • P a b)=
       (∑a:Perm (Fin k),spechtChar ν a • psumPart σ ℤ a.partition)*
       (∑b:Perm (Fin r),psumPart σ ℤ b.partition) := by
    simp only [P,psumPart_partition_finSumPerm,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc]
  have basis := Fintype.linearIndependent_iffₛ.mp (linearIndependent_schurPoly (R:=ℤ) (σ:=σ)
       (show k+r ≤ Fintype.card σ by simp [σ])) c d
  apply basis _ q₀
  rw [←expand,factor,sum_spechtChar_smul_psumPart,power_sum_unweighted]
  have scalar (a b:ℕ) (u v:MvPolynomial σ ℤ) :
      (a • u)*(b • v)=((a:ℤ)*b) • (v*u) := by
    simp only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    ring
  rw [scalar,hsymm_mul_schurPoly,Finset.smul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro q _
  by_cases e:(YoungDiagram.ofPartition q).InterlacedBy (YoungDiagram.ofPartition ν) <;> simp [e,d]

#print axioms finite_block_pieri
end
end KiwiLean.S0047.CriticalHook
