import KiwiLean.S0047.EnlargedTwelveHighOptimal
import KiwiLean.S0047.EnlargedMarkedRegularTransfer
import KiwiLean.S0047.EnlargedBandSrcBandBandGluing
import KiwiLean.S0047.EnlargedBandSrcBandBandCriterion

/-! Discharge the marked support map at index twelve from the regular
cyclic theorem at ten. The two Hall support implications are separate.
The placement argument follows EnlargedTilePhysical. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Marked Representation

private def test : List (ℕ × ℕ) → ℕ → Bool
  | [],_ => true
  | (a,b)::l,i => decide (b = 0 ∨ 4 ≤ i ∧ i+a+4 ≤ 23) && test l (i+a)

private theorem positions (ps : List (ℕ × ℕ)) (i : ℕ) (H : test ps i = true) :
    FlagColumns.columnsAway 23 ps i := by
  induction ps generalizing i with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
    exact ⟨fun ne => (of_decide_eq_true A).resolve_left ne,ih _ B⟩

attribute [local irreducible] signedMultiplicity in
theorem tiles_of_level {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (level : Cut.CyclicRegularLevel 10) : TilesSupport hn := by
  intro μ V tiles
  let r := armRadius n
  have de : r%2 ≤ 1 := by omega
  have er : r = 2*(r/2)+r%2 := by omega
  have E : candidate 12 (r/2) (r%2) = largeDiagram n hn := by
    rw [candidate_eq_enlarged _ _ _ (by decide),prescribed_source hn hm]
    unfold source
    congr 1;omega
  let T : Tableau n (candidate 12 (r/2) (r%2)) := E.symm ▸ largeTableau n hn
  obtain ⟨d,ps,x,y,l,lo,du,base,extra,total,good,count,A,order,fit,sub⟩ := tiles
  obtain ⟨X,Y,xs,orig,inc⟩ := prefix_lift_reserved μ order fit
  let s := columnShape (ps.map (fun p => p.1+p.2))
  let e := columnShape (ps.map Prod.snd)
  have size : s.card = candidateBandSize T := by
    rw [candidateBandSize_eq (by decide : 4 ≤ 12) de er T]
    exact (columnShape_card _).trans total
  have support : ∀ u : Tableau (candidateBandSize T) s,
      ∃ f : IntertwiningMap (spechtRep u)
        (cyclic (wordRep _ _) (candidateBandWord (by decide : 4 ≤ 12) T)).toRepresentation,
        f ≠ 0 := by
    intro u
    let a := canonicalTableau (ShortColumns.shape (r/2) (r%2))
      ((ShortColumns.card _ _ de).trans er.symm)
    obtain ⟨F,Fr,Fc⟩ := columnShape_placement (ps.map (fun p => p.1+p.2))
    obtain ⟨G,Gr,Gc⟩ := columnShape_placement (ps.map Prod.snd)
    have clear := positions ps 0 (A test (fun _ => rfl) (fun _ _ _ _ => rfl))
    apply candidateBandWord_support_of_columns (by decide : 4 ≤ 12) de er du T a a ps base extra
      (fun p h => ⟨(good p h).1,(good p h).2.1⟩) (fun p h => (good p h).2.2.1)
      clear s e ((columnShape_card _).trans extra) ?_ ?_ F Fr Fc G Gr Gc u
    · apply even_colshape
      intro v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
      exact (good p hp).2.2.2
    · simpa only [e,columnShape_rowLen] using count
  have both := signed_of_regular_band (by decide : 4 ≤ 12) level T X Y xs μ orig V s size
    ((sub_columns_sound sub).trans inc) support
  intro p
  rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p]
  exact both p

attribute [local irreducible] signedMultiplicity in
theorem optimal_of_level_and_hall {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (reduce : (∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) →
      OptimalSplitSource (largeTableau n hn))
    (level : Cut.CyclicRegularLevel 10) (columns : ColumnsSupport (armRadius n))
    (rows : RowsSupport (armRadius n)) :
    OptimalSplitSource (largeTableau n hn) :=
  optimal_of_high_support hn hm reduce (tiles_of_level hn hm level) columns rows

#print axioms tiles_of_level
#print axioms optimal_of_level_and_hall
end
end KiwiLean.S0047.TwelveResidual
