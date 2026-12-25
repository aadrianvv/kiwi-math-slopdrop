import KiwiLean.S0047.EnlargedMarkedLR
import KiwiLean.S0047.EnlargedMarkedReserve
import KiwiLean.S0047.LargeWitness

/-! A local version of the marked subdiagram transfer. It takes only
the regular cyclic level two indices below the source. This separates
the finite staircase certificates from the physical LR argument. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation

theorem signed_of_regular_band {n M b δ : ℕ} (hm : 4 ≤ M)
    (level : Cut.CyclicRegularLevel (M-2)) (t : Tableau n (candidate M b δ))
    (x y : ℕ) (l : List ℕ) (μ : YoungDiagram)
    (orig : μ = columnShape ((x+3)::(y+2)::l)) (V : Tableau n μ)
    (s : YoungDiagram) (size : s.card = candidateBandSize t)
    (inc : s ≤ columnShape (x::y::l))
    (band : ∀ u : Tableau (candidateBandSize t) s,
      ∃ f : IntertwiningMap (spechtRep u)
        (cyclic (wordRep _ _) (candidateBandWord hm t)).toRepresentation, f ≠ 0) :
    ∀ p, 0 < signedMultiplicity t V p := by
  obtain ⟨L,weight,out,reg⟩ := reserved_band_columns (M-2) x y l s inc
  have E : ColumnLR.out L = μ := out.trans orig.symm
  have ns : μ.card = n := by simpa using (Fintype.card_congr V).symm
  have ts : (inn L).card = (staircase (M-2)).card := by
    have H := (Classical.choice (column_lr L)).card_eq
    rw [weight,E,size,ns] at H
    have G := candidateBandSize_add t
    omega
  let a := (inn L).toPartition ts
  let c := s.toPartition size
  let z := μ.toPartition ns
  have A : partitionDiagram a = inn L := YoungDiagram.ofPartition_toPartition _
  have B : partitionDiagram c = s := YoungDiagram.ofPartition_toPartition _
  have Z : partitionDiagram z = μ := YoungDiagram.ofPartition_toPartition _
  have cy := level _ (A.symm ▸ reg) (partitionTableau a)
  rw [←B] at band
  have G := marked_column_signed hm t a c z L A (B.trans weight.symm) (Z.trans E.symm)
    cy (band (partitionTableau c))
  intro p
  rw [←signedMultiplicity_shape rfl Z t t (partitionTableau z) V p]
  exact G p

#print axioms signed_of_regular_band
end
end KiwiLean.S0047.Marked
