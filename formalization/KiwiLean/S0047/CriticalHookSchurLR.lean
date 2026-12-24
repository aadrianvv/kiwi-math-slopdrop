import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-! Literal LR coefficients of products over an arbitrary finite alphabet,
transporting Tau Ceti's tableau formula from its canonical alphabet. -/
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

#print axioms schur_mul_lr
end
end KiwiLean.S0047.CriticalHook
