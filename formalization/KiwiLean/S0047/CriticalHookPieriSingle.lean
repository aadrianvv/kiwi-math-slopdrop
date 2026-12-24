import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
namespace KiwiLean.S0047.CriticalHook
open TauCeti MvPolynomial Finset
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical
theorem single_pieri {r : ℕ} (b : Nat.Partition r) (N h : ℕ) :
    hsymm (Fin N) ℤ h * schurPoly (Fin N) ℤ b =
      ∑ z : Nat.Partition (r+h) with (ofPartition z).InterlacedBy (ofPartition b), schurPoly (Fin N) ℤ z := by
  have E : instDecidableEqFin N = (fun a b : Fin N => Classical.propDecidable (a=b)) :=
    Subsingleton.elim _ _
  rw [E]
  exact TauCeti.hsymm_mul_schurPoly (R:=ℤ) (σ:=Fin N) b h
theorem single_pieri_weighted {r : ℕ} (b : Nat.Partition r) (N h : ℕ) (c:ℤ) :
    hsymm (Fin N) ℤ h * (c • schurPoly (Fin N) ℤ b) =
      ∑ z : Nat.Partition (r+h), (if (ofPartition z).InterlacedBy (ofPartition b) then c else 0) • schurPoly (Fin N) ℤ z := by
  rw [mul_smul_comm,single_pieri,Finset.sum_filter,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro z _
  by_cases X:(ofPartition z).InterlacedBy (ofPartition b) <;> simp [*]
#print axioms single_pieri_weighted
end
end KiwiLean.S0047.CriticalHook
