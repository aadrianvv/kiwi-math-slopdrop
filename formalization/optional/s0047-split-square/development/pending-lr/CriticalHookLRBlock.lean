import KiwiLean.S0047.CriticalHookFrobeniusBase
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-! True unsquared two-block restriction in a finite alphabet. The coefficients
are literal Littlewood–Richardson tableau counts; no identification with a
skew Specht module or restricted character is presupposed. -/
namespace KiwiLean.S0047.CriticalHook
open TauCeti MvPolynomial Finset Equiv Equiv.Perm
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

def lrCount {k r n:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition n) : ℕ :=
  Nat.card (LRTableau (ofPartition a) (ofPartition z) (ofPartition b))

lemma schur_mul_lr {σ:Type*} [Fintype σ] {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) :
  schurPoly σ ℤ a*schurPoly σ ℤ b=∑z:Nat.Partition (k+r),lrCount a b z • schurPoly σ ℤ z := by
  have t:=diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
    (R:=ℤ) (N:=Fintype.card σ) (ofPartition a) (ofPartition b)
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at t
  have tt:=congrArg (rename (Fintype.equivFin σ).symm) t
  rw [map_mul,←schurPoly_eq_rename,←schurPoly_eq_rename,map_sum] at tt
  rw [tt];apply Finset.sum_congr rfl;intro z _
  rw [map_nsmul,←schurPoly_eq_rename];rfl

/-- The irreducible character on a genuine disjoint block permutation has the
entire LR character expansion, with no numerical restriction on the blocks. -/
theorem block_character_lr {k r:ℕ} (z:Nat.Partition (k+r)) (u:Perm (Fin k)) (v:Perm (Fin r)) :
  spechtChar z (finSumPerm u v)=∑a:Nat.Partition k,∑b:Nat.Partition r,
     spechtChar a u*spechtChar b v*(lrCount a b z:ℤ) := by
  let σ:=Fin (k+r)
  let L (w:Nat.Partition (k+r)):=spechtChar w (finSumPerm u v)
  let C (w:Nat.Partition (k+r)):=∑a:Nat.Partition k,∑b:Nat.Partition r,
    spechtChar a u*spechtChar b v*(lrCount a b w:ℤ)
  have i:=Fintype.linearIndependent_iffₛ.mp (linearIndependent_schurPoly (R:=ℤ) (σ:=σ)
    (show k+r ≤ Fintype.card σ by simp [σ])) L C
  apply i _ z
  have prod (a:Nat.Partition k) (b:Nat.Partition r) :
     (spechtChar a u • schurPoly σ ℤ a)*(spechtChar b v • schurPoly σ ℤ b)=
       ∑w:Nat.Partition (k+r), (spechtChar a u*spechtChar b v*(lrCount a b w:ℤ)) • schurPoly σ ℤ w := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,schur_mul_lr,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro w _
    rw [←natCast_zsmul,smul_smul]
  change (∑w:Nat.Partition (k+r),spechtChar w (finSumPerm u v) • schurPoly σ ℤ w)=_
  rw [←power_sum_block_coordinates,psumPart_partition_finSumPerm,power_sum_block_coordinates,power_sum_block_coordinates]
  simp only [Finset.sum_mul,Finset.mul_sum,prod]
  unfold C
  simp only [Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm];arg 2;intro a;rw [Finset.sum_comm]

#print axioms block_character_lr
end
end KiwiLean.S0047.CriticalHook
