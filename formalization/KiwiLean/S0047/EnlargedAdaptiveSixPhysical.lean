import KiwiLean.S0047.EnlargedAdaptiveSixPosition
import KiwiLean.S0047.EnlargedAdaptivePhysical
/-! A six-active-column physical band at index fourteen, beyond the
generic five-column bound. Path lengths before/after all marked cells
are exactly four and five, so its flag contraction is unaltered. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape
theorem six_tiles_away (r:ℕ):OAI.Saxl.FlagColumns.columnsAway 27 (sixTiles r) 0:=by
  norm_num [sixTiles,sixTile,OAI.Saxl.FlagColumns.columnsAway]

theorem signed_fourteen_tall_block (n:ℕ) (hn:65≤n) (hm:parityIndex n=14) (r:ℕ)
    (rad:armRadius n=r) (R:r≤23) (μ:YoungDiagram) (V:Tableau n μ)
    (six:11≤μ.colLen 5) (ten:8≤μ.colLen 9):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have de:r%2≤1:=by omega
  have radd:r=2*(r/2)+r%2:=by omega
  have E:candidate 14 (r/2) (r%2)=largeDiagram n hn:=by
    rw [candidate_eq_enlarged _ _ _ (by decide:4≤14)]
    unfold largeDiagram;congr 1 <;>omega
  let T:Tableau n (candidate 14 (r/2) (r%2)):=E.symm ▸ largeTableau n hn
  obtain ⟨x,y,v,orig,inc⟩:=six_real_reserves μ r six ten
  let s:=columnShape (sixBody r);let e:=columnShape (sixExtras r)
  have sc:s.card=candidateBandSize T:=by
    rw [candidateBandSize_eq (by decide:4≤14) de radd T,show s.card=(sixBody r).sum from columnShape_card _]
    exact (six_extras r R).2
  have band:∀u:Tableau (candidateBandSize T) s,∃f:IntertwiningMap (spechtRep u)
      (cyclic (wordRep _ _) (candidateBandWord (by decide:4≤14) T)).toRepresentation,f≠0:=by
    intro u
    let a:=canonicalTableau (ShortColumns.shape (r/2) (r%2)) ((ShortColumns.card _ _ de).trans radd.symm)
    obtain ⟨F,Fr,Fc⟩:=columnShape_placement (sixBody r)
    obtain ⟨G,Gr,Gc⟩:=columnShape_placement (sixExtras r)
    exact candidateBandWord_support_of_columns (by decide:4≤14) de radd (by decide:3≤4) T a a
      (sixTiles r) rfl (six_extras r R).1 (six_bounded r).1 (six_bounded r).2 (six_tiles_away r)
      s e ((columnShape_card _).trans (six_extras r R).1) (six_extra_shape r).1 (six_extra_shape r).2 F Fr Fc G Gr Gc u
  have out:=signed_of_reserved_subband (by decide:10≤14) T x y v μ orig V s sc inc band
  intro p
  rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p];exact out p
#print axioms signed_fourteen_tall_block
end
end KiwiLean.S0047.Marked
