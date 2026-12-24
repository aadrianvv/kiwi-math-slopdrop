import KiwiLean.S0047.CriticalHookLRBlock
import KiwiLean.S0047.CriticalHookTabCount
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-! Read literal LR multiplicities off a skew tableau generating function by
comparing two Schur-basis expansions of the *same* shifted product of complete
symmetric functions. The finite alphabet may be empty or shorter than a shape. -/
namespace KiwiLean.S0047.CriticalHook
open TauCeti Finset MvPolynomial SkewPieri
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

lemma count_dual {k r n:ℕ} (a:Nat.Partition k) (z:Nat.Partition (k+r)) (d:Fin n→₀ℕ) (hd:d.degree=r) :
  (Nat.card (WeightedTabs (ofPartition a) (ofPartition z) (fun i=>d i)):ℤ)=
  ∑b:Nat.Partition r,(schurPoly (Fin n) ℤ b).coeff d * (lrCount a b z:ℤ) := by
  let σ:=Fin (k+r)
  let W (b:Nat.Partition r):=(schurPoly (Fin n) ℤ b).coeff d
  let L (w:Nat.Partition (k+r)):ℤ:=Nat.card (WeightedTabs (ofPartition a) (ofPartition w) (fun i=>d i))
  let C (w:Nat.Partition (k+r)):ℤ:=∑b:Nat.Partition r,W b*(lrCount a b w:ℤ)
  have main:=shifted_complete (k+r) a (fun i=>d i) (k+r) (congrArg (k+·) ((Finsupp.degree_eq_sum d).symm.trans hd))
  apply Fintype.linearIndependent_iffₛ.mp (linearIndependent_schurPoly (σ:=σ) (R:=ℤ) (by simp [σ])) L C _ z
  calc
    _ = schurPoly σ ℤ a * ∏i,hsymm σ ℤ (d i):=main.symm
    _ = ∑b:Nat.Partition r, W b • (schurPoly σ ℤ a*schurPoly σ ℤ b):=by
      rw [prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly σ hd,Finset.mul_sum];simp only [mul_smul_comm,W]
    _ = _ :=by
      simp_rw [schur_mul_lr,Finset.smul_sum];rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro w _;change _=(∑b:Nat.Partition r,W b*_) • _
      rw [Finset.sum_smul];apply Finset.sum_congr rfl;intro b _
      rw [←natCast_zsmul,smul_smul]

def trueLRPoly (n:ℕ) {k r:ℕ} (a:Nat.Partition k) (z:Nat.Partition (k+r)) :=
  ∑b:Nat.Partition r,(lrCount a b z:ℤ) • schurPoly (Fin n) ℤ b

theorem true_skew_lr (n:ℕ) {k r:ℕ} (a:Nat.Partition k) (z:Nat.Partition (k+r)) :
  skewSchurPoly n ℤ (ofPartition a) (ofPartition z)=trueLRPoly n a z := by
  apply MvPolynomial.ext;intro d
  by_cases hd:d.degree=r
  · rw [coeff_skewSchurPoly]
    have ew:{T:BoundedSkewSSYT n (ofPartition a) (ofPartition z) // T.weight=d} ≃
      WeightedTabs (ofPartition a) (ofPartition z) (fun i=>d i) :=
        Equiv.subtypeEquivRight fun T=>⟨fun h i=>DFunLike.congr_fun h i,fun h=>Finsupp.ext h⟩
    rw [Nat.card_congr ew,count_dual a z d hd,trueLRPoly,coeff_sum]
    apply Finset.sum_congr rfl;intro b _;rw [coeff_smul,zsmul_eq_mul];ring
  · have L:(skewSchurPoly n ℤ (ofPartition a) (ofPartition z)).IsHomogeneous r:=by
      simpa only [YoungDiagram.card_ofPartition,Nat.add_sub_cancel_left] using
        (isHomogeneous_skewSchurPoly (R:=ℤ) (n:=n) (inner:=ofPartition a) (outer:=ofPartition z))
    have R:(trueLRPoly n a z).IsHomogeneous r:=
      IsHomogeneous.sum _ _ _ (fun b _=>(isHomogeneous_schurPoly (σ:=Fin n) (R:=ℤ) b).smul _)
    have good {P:MvPolynomial (Fin n) ℤ} (h:P.IsHomogeneous r) : P.coeff d=0 := by
      apply MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero h d
      exact (Finsupp.degree_eq_weight_one d ▸ hd)
    rw [good L,good R]

#print axioms true_skew_lr
end
end KiwiLean.S0047.CriticalHook
