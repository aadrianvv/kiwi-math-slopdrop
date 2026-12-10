module
public import KiwiLean.P3aConstantConstruction
public import KiwiLean.P3aConstantFactors

/-! Constructive half of the prime-valuation criterion for attainable constants. -/
public section
namespace KiwiLean.P3a
open Finset

/-- All valuation choices in the criterion can be attained simultaneously by one
infinite set of positive integers, for the original ordering of the weights. -/
theorem prescribed_constant_sufficiency {ι : Type*} [Fintype ι] {B : Finset ℕ}
    (hz : 0 ∈ B) (hd : 2 ≤ B.card) {b c : ℕ} (hb : 1 < b) (hc : 0 < c)
    (e : ι ≃ B) (w : ι → ℕ) (hw : ∀ i, w i = b^(e i).val)
    (hbase : ∀ p, p.Prime → p ∣ b →
      FoldSumset (IsCoverExcess B) (b.factorization p) (c.factorization p))
    (hout : ∀ p, p.Prime → ¬ p ∣ b →
      ∃ u v : ℕ, c.factorization p = B.card*u + (B.card-1)*v) : Achieves w c := by
  obtain ⟨k,m,Q,hk,hm,hQ,_,_,he⟩ := exists_constantFactors (by omega : b ≠ 0) hc.ne' hbase hout
  have hp := prod_primeSlot (by omega : b ≠ 0)
  let R : RadixCoding (primeSlot b) b := cast (congrArg (RadixCoding (primeSlot b)) hp) (factorCoding _ (primeSlot b))
  have h := achieves_mixed_product hb hz hd (primeSlot b) k (fun i => (primeSlot_prime i).two_le)
    R hk hm hQ
  rw [he]
  exact (funext hw) ▸ achieves_reindex e h

#print axioms prescribed_constant_sufficiency
end KiwiLean.P3a
