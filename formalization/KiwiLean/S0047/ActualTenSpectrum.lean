import KiwiLean.S0047.FiniteTenSpectrum
import KiwiLean.S0047.SpechtRowCharacter
import KiwiLean.S0047.RowMultiplicity
import KiwiLean.S0047.RequiredTen

/-! Complete signed-square universality at degree 10, for the single literal self-conjugate
staircase (4,3,2,1). The positive ranks hold simultaneously for every (genuine) Specht. -/
namespace KiwiLean.S0047
open YoungDiagram OAI.Saxl TauCeti
noncomputable section

private theorem tenChar_genuine {μ : YoungDiagram} (t : Tableau 10 μ) (g : Equiv.Perm (Fin 10)) :
    (tenChar μ.rowLens (g.partition.parts.sort (· ≥ ·)) : ℂ) = (spechtRep t).character g := by
  let p := (partitionEquivConjClasses 10).symm (ConjClasses.mk g)
  have he : p.parts = g.partition.parts := parts_partitionEquivConjClasses_symm_mk 10 g
  let c := g.partition.parts.sort (· ≥ ·)
  have eqC : (ofPartition p).rowLens = c := by simp only [c,rowLens_ofPartition_eq_sort_parts,he]
  have hsum : c.sum = 10 := by rw [←eqC,sum_rowLens_eq_card,card_ofPartition]
  have hc : c ∈ partitionRows c.sum c.sum := by
    rw [hsum,←eqC]; simpa only [card_ofPartition] using rowLens_in_partitionRows (ofPartition p)
  have hn : μ.card = 10 := by simpa using (Fintype.card_congr t).symm
  have ht : μ.rowLens ∈ partitionRows c.sum c.sum := by
    rw [hsum,←hn]; exact rowLens_in_partitionRows μ
  rw [show tenChar μ.rowLens (g.partition.parts.sort (· ≥ ·)) = mnRows μ.rowLens c from
    tenChar_eq_mnRows (c:=c) hsum.le hc ht]
  exact mnRows_eq_OAI_character t g

theorem degree_ten_signed_spectrum (a : Tableau 10 (finiteSource 0)) {μ : YoungDiagram}
    (t : Tableau 10 μ) :
    0 < signedMultiplicity a t true ∧
    if μ.rowLens ∈ exteriorExceptionsTen then signedMultiplicity a t false = 0
    else 0 < signedMultiplicity a t false := by
  have hn : μ.card = 10 := by simpa using (Fintype.card_congr t).symm
  have h := signed_row_spectrum_ten (hn ▸ rowLens_in_partitionRows μ)
  rw [←finiteSource_zero_rows] at h
  simp only [rowNumerator_eq_signedMultiplicity a t _ tenChar (tenChar_genuine a) (tenChar_genuine t)] at h
  have hN : (Nat.factorial 10 : ℤ) = 3628800 := by decide
  rw [hN] at h
  by_cases hh : μ.rowLens ∈ exteriorExceptionsTen <;> simp [hh] at h ⊢ <;> omega

theorem degree_ten_optimal_split_square (a : Tableau 10 (finiteSource 0)) :
    OptimalSplitSource a := by
  apply (optimal_iff_double_required (by decide) a (finiteSource_self_conjugate 0)).mpr
  intro μ t h
  simpa only [ite_eq_right (exteriorRequired_not_exceptionTen μ h)] using degree_ten_signed_spectrum a t

#print axioms degree_ten_signed_spectrum
#print axioms degree_ten_optimal_split_square
end
end KiwiLean.S0047
