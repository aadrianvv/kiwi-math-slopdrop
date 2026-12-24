import KiwiLean.S0047.CriticalHookTabFiberCount
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-! The coefficient in an arbitrary product of complete symmetric functions
started at the Schur function of a nonempty inner partition. This is the
skew analogue of `TauCeti/…/Schur/HsymmPart.lean` (Apache-2.0). -/
namespace KiwiLean.S0047.CriticalHook.SkewPieri
open TauCeti Finset MvPolynomial
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

set_option maxHeartbeats 70000
private lemma shifted_empty (N:ℕ) {k:ℕ} (a:Nat.Partition k) (d:Fin 0→ℕ) (s:ℕ) (hs:k+∑i,d i=s) :
    diagramSchurPoly N ℤ (ofPartition a) * ∏i,hsymm (Fin N) ℤ (d i)=
      ∑q:Nat.Partition s, (Nat.card (WeightedTabs (ofPartition a) (ofPartition q) d):ℤ) • diagramSchurPoly N ℤ (ofPartition q):=by
    simp only [Fin.sum_univ_zero,add_zero] at hs;subst s;rw [Fin.prod_univ_zero,mul_one];symm
    rw [Finset.sum_eq_single a]
    · rw [empty_alphabet,ite_eq_left rfl,Nat.cast_one,one_smul]
    · intro b _ h;have nz:ofPartition a≠ofPartition b:=fun eq=>h (YoungDiagram.ofPartition_injective eq).symm
      rw [empty_alphabet,ite_eq_right nz,Nat.cast_zero,zero_smul]
    · simp
theorem shifted_diagram (N:ℕ) {k:ℕ} (a:Nat.Partition k) : ∀{t:ℕ} (d:Fin t→ℕ) (s:ℕ),
    k+∑i,d i=s → diagramSchurPoly N ℤ (ofPartition a) * ∏i,hsymm (Fin N) ℤ (d i)=
      ∑q:Nat.Partition s, (Nat.card (WeightedTabs (ofPartition a) (ofPartition q) d):ℤ) • diagramSchurPoly N ℤ (ofPartition q)
  | 0,d,s,hs=>shifted_empty N a d s hs
  | t+1,d,s,hs=>by
    rw [Fin.sum_univ_castSucc,←Nat.add_assoc] at hs;subst s
    let k0:=k+∑i:Fin t,d i.castSucc
    rw [Fin.prod_univ_castSucc,←mul_assoc,shifted_diagram N a _ k0 rfl,mul_comm,Finset.mul_sum]
    have pieri (b:Nat.Partition k0) : hsymm (Fin N) ℤ (d (Fin.last t)) * diagramSchurPoly N ℤ (ofPartition b) =
        ∑ q:Nat.Partition (k0+d (Fin.last t)) with (ofPartition q).InterlacedBy (ofPartition b),diagramSchurPoly N ℤ (ofPartition q) :=
      by
        have h:=hsymm_mul_diagramSchurPoly (R:=ℤ) (N:=N) (ofPartition b) (d (Fin.last t))
        rwa [YoungDiagram.card_ofPartition] at h
    simp_rw [mul_smul_comm,pieri,Finset.smul_sum,Finset.sum_filter]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro q _
    rw [count_next _ _ d k0 (YoungDiagram.card_ofPartition _),Nat.cast_sum,Finset.sum_smul,Finset.sum_filter]

theorem shifted_complete (N:ℕ) {k:ℕ} (a:Nat.Partition k) {t:ℕ} (d:Fin t→ℕ) (s:ℕ) (hs:k+∑i,d i=s) :
    schurPoly (Fin N) ℤ a * ∏i,hsymm (Fin N) ℤ (d i)=
      ∑q:Nat.Partition s, (Nat.card (WeightedTabs (ofPartition a) (ofPartition q) d):ℤ) • schurPoly _ ℤ q:=by
  let σ:=Fin N
  have H:=shifted_diagram (Fintype.card σ) a d s hs
  apply_fun rename (Fintype.equivFin σ).symm at H
  rw [map_mul,map_prod,map_sum] at H
  simp only [rename_hsymm,map_smul,←schurPoly_eq_rename] at H
  exact H

#print axioms shifted_complete
end
end KiwiLean.S0047.CriticalHook.SkewPieri
