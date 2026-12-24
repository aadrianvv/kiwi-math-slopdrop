import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic

/-! True integer Frobenius coordinates at each permutation in any finite alphabet. -/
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

#print axioms power_sum_block_coordinates
end
end KiwiLean.S0047.CriticalHook
