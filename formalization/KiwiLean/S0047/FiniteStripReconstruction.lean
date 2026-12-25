import KiwiLean.S0047.FiniteStripReconstructionTable
import KiwiLean.S0047.FiniteUniversalPeel
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
/-- First-row gap reduction at the literal prescribed finite source. -/
theorem finite_strip_transfer (a:Fin 49) (μ:YoungDiagram)
    (room:μ.rowLen 1+stripGap a≤μ.rowLen 0)
    (H:Both (finiteSource (stripDonor a)) (stripRemainder μ (stripGap a))):
    Both (finiteSource (stripIndex a)) μ:=by
  obtain ⟨_,C,D,_,turn,perm⟩:=strip_data_ok a
  rw [←source_as_rows] at H
  have G:=trivial_packets_both H C D turn perm
  rw [source_as_rows] at G
  change Both (finiteSource (stripIndex a)) (hAdd (stripRemainder μ (stripGap a)) (rect 1 (stripGap a))) at G
  rwa [strip_restore room] at G

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem finite_strip_of_donor (a:Fin 49) (μ:YoungDiagram) (V:Tableau ((stripIndex a).val+10) μ)
    (room:μ.rowLen 1+stripGap a≤μ.rowLen 0) (width:2+stripGap a≤μ.rowLen 0)
    (height:3≤μ.colLen 0)
    (A:OptimalSplitSource (canonicalTableau (finiteSource (stripDonor a)) (finiteSource_card (stripDonor a)))):
    Both (finiteSource (stripIndex a)) μ:=by
  apply finite_strip_transfer a μ room
  apply supported_remainder _ A μ _ room width height
  have size:μ.card=(stripIndex a).val+10:=by simpa using (Fintype.card_congr V).symm
  have K:=(strip_data_ok a).2.2.2.1
  exact size.trans K.symm
#print axioms finite_strip_transfer
#print axioms finite_strip_of_donor
end
end KiwiLean.S0047.FiniteCore
