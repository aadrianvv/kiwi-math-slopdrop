import KiwiLean.S0047.Middle27AllCompact
import KiwiLean.S0047.Middle27ExactBandCover
import KiwiLean.S0047.Middle27SparseEdge
/-! Read the actual final two tag classes of the original 1,398-row table. -/
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Seven Middle27Sparse Middle27Genuine
noncomputable section
private theorem actual_edge (t : Tableau 27 μ) (shape : μ.rowLens=edge) : Both (finiteSource 17) μ := by
  intro p
  let a := canonicalTableau _ (finiteSource_card 17)
  have S : (finiteSource 17).rowLens=sourceRows := by
    change (ofRowLens (finiteSourceRows 17) _).rowLens = sourceRows
    rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 17, 0 < x)]
    rfl
  exact Occurs.from_one a t (true_two_column a t S (finiteSource_self_conjugate 17) shape p)

attribute [local irreducible] finiteSource signedMultiplicity

/-- The actual S27 source, both genuine exchange sectors, as recorded on the
39 compact entries and the exceptional two-column entry. No earlier universal
Specht theorem is among the premises. -/
theorem true_final_records {μ : YoungDiagram} (t : Tableau 27 μ) (b : CertificateBand)
    (hb : b∈literalBands) {l : List ℕ} {q : Hint} (row : μ.rowLens=b.1::b.2.1::l)
    (read : (l,q)∈(rowTail b).zip b.2.2) (tag : 2 ≤ q.1) : Both (finiteSource 17) μ := by
  have K := scan_at_record (p:=pass b.1 b.2.1) (every_band_passes b hb) read
  have n0 : q.1 ≠ 0 := by omega
  have n1 : q.1 ≠ 1 := by omega
  by_cases c : q.1=2
  · have g : Listed (b.1::b.2.1::l) q.2.1 :=
      of_decide_eq_true (by simpa only [pass,ite_eq_right n0,ite_eq_right n1,ite_eq_left c] using K)
    rw [←row] at g
    obtain ⟨le,peak,rs⟩ := g
    have E : columnShape (closeColumns[q.2.1]!) = μ := by
      apply YoungDiagram.equivListRowLens.injective
      apply Subtype.ext
      exact (profile_eq peak).trans rs
    rw [←E]
    apply compact27_actual
    rw [getElem!_pos closeColumns q.2.1 le]
    exact List.getElem_mem _
  · apply actual_edge t
    apply row.trans
    exact of_decide_eq_true (by simpa only [pass,ite_eq_right n0,ite_eq_right n1,ite_eq_right c] using K)

/-- Once a verifier knows both sectors for every *original* tag 0 and tag 1,
the whole geometric tall/narrow region follows. Neither an unverified cardinality
match nor a generic witness containing an unpinned route can fill a row. -/
theorem tall_from_two_record_classes (μ : YoungDiagram) (t : Tableau 27 μ)
    (rank : ∀ b∈literalBands, ∀ l q, μ.rowLens=b.1::b.2.1::l →
        (l,q)∈(rowTail b).zip b.2.2 → q.1=0 → Both (finiteSource 17) μ)
    (routed : ∀ b∈literalBands, ∀ l q, μ.rowLens=b.1::b.2.1::l →
        (l,q)∈(rowTail b).zip b.2.2 → q.1=1 → Both (finiteSource 17) μ)
    (height : 7 ≤ μ.colLen 0) (wide : 2 ≤ μ.rowLen 0)
    (thin : μ.rowLen 0 ≤ max 2 (μ.rowLen 1)+3) : Both (finiteSource 17) μ := by
  obtain ⟨b,hb,l,q,row,hit⟩ := actual_band_row t height wide thin
  by_cases zero : q.1=0
  · exact rank b hb l q row hit zero
  by_cases one : q.1=1
  · exact routed b hb l q row hit one
  exact true_final_records t b hb row hit (by omega)

#print axioms true_final_records
#print axioms tall_from_two_record_classes
end
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
