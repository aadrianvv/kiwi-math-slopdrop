import KiwiLean.S0047.Finite26PhysicalOrder
import KiwiLean.S0047.Finite26SourceTrace
import KiwiLean.S0047.Finite26SuffixCorrect

/-! A direct bridge from the fixed degree-26 list calculation to the two
multiplicities of the actual Specht modules. No modification of the old
finite atlas, nor any new copy of its long character table, is needed. -/

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

private theorem good_eq (L : List NativeSuffix.Entry) (v : List ℕ) (p : Bool) :
    PhysicalList.listGood 26 NativeChars.directEndpoint NativeWeights.U (L.map convert) v p =
    NativeSuffix.listGood 26 NativeChars.directEndpoint NativeWeights.U L v p := by
  simp only [PhysicalList.listGood,NativeSuffix.listGood,List.map_map]
  rfl

private theorem check_eq (L : List NativeSuffix.Entry) (v : List ℕ) :
    PhysicalList.listCheck 26 directEndpoint NativeWeights.U (L.map convert) NativeSuffix.limit v =
    NativeSuffix.listCheck 26 NativeChars.directEndpoint NativeWeights.U L NativeSuffix.limit v := by
  rw [←Compact.direct_agrees]
  simp only [PhysicalList.listCheck,NativeSuffix.listCheck,←List.map_take,good_eq]
  rfl

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem of_cell (a : Tableau 26 (finiteSource 16)) {μ : YoungDiagram}
    (t : Tableau 26 μ) (hr : ExteriorRequired μ) (h7 : 6 < μ.colLen 0)
    (h23 : μ.colLen 0 < 23) (hgap : μ.rowLen 0 < max 2 (μ.rowLen 1)+4)
    (hx : ∀ g : Equiv.Perm (Fin 26), (NativeWeights.X g.cycleType : ℂ) = (spechtRep a).character g)
    (ok : NativeSuffix.targetOK μ.rowLens = true) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  change NativeSuffix.targetFor NativeSuffix.fitted μ.rowLens = true at ok
  rw [NativeSuffix.fitted_eq] at ok
  unfold NativeSuffix.targetFor NativeSuffix.sixOffCheck at ok
  have off : ¬ (μ.rowLens.length ≤ 6 ∨ 26 ≤ μ.rowLens.length+3 ∨
      max 2 (NativeChars.readRow μ.rowLens 1)+4 ≤ NativeChars.readRow μ.rowLens 0) := by
    change ¬ (μ.rowLens.length ≤ 6 ∨ 26 ≤ μ.rowLens.length+3 ∨
      max 2 (readRow μ.rowLens 1)+4 ≤ readRow μ.rowLens 0)
    simp only [length_rowLens,readRow_rowLens]
    omega
  rw [ite_eq_right off] at ok
  have cell : shortPairCheck 26 directEndpoint NativeWeights.X NativeWeights.U
      (book.map PhysicalList.Entry.cls) NativeSuffix.limit μ.rowLens = true := by
    rw [PhysicalList.check_eq checked]
    exact (check_eq NativeSuffix.entries μ.rowLens).trans ok
  have need : rowNeedsBoth μ.rowLens = true := by
    simpa only [rowNeedsBoth,length_rowLens,readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hr
  simp only [shortPairCheck,need,Bool.not_true,Bool.false_or,Bool.and_eq_true] at cell
  let Y := shortTarget 26 directEndpoint μ.rowLens
  let C := prefixAt (book.map PhysicalList.Entry.cls) (NativeSuffix.limit μ.rowLens)
  have signed (p : Bool) (hc : prefixGood 26 NativeWeights.X Y NativeWeights.U C p = true) :
      0 < signedMultiplicity a t p := by
    have H := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p NativeWeights.X Y hx _ C _ H.1
    · simpa only [←quickClassCatalogue_eq,SourceTrace.energy_checked] using H.2
    · exact fun g => shortTarget_genuine t le_rfl directEndpoint (directEndpoint_correct 26) g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact PhysicalList.checked_order checked u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨signed true cell.1,signed false cell.2⟩

#print axioms of_cell

end
end KiwiLean.S0047.FiniteAtlas26.Physical
