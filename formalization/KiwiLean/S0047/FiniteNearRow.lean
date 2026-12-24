import KiwiLean.S0047.StaircaseFourAll
import KiwiLean.S0047.TwoRowShapeGeometry

/-! Lift the degree-ten double sectors through the *actual* finite witness table, using no
additional character value. This covers the prescribed source at every degree 46 through 64
and also all earlier rows for which the explicit four-row containment test passes. -/
namespace KiwiLean.S0047
open YoungDiagram OAI.Saxl OAI.Saxl.Columns Shape
noncomputable section

def rowsShape (u : List ℕ) : YoungDiagram := (columnShape u).transpose

theorem rowsShape_rowLens (α : YoungDiagram) : rowsShape α.rowLens = α := by
  have h := original_columns α.transpose
  simp only [transpose_transpose] at h
  simp only [rowsShape,h,transpose_transpose]

theorem rowsShape_perm {v w : List ℕ} (h : v.Perm w) : rowsShape v = rowsShape w := by
  unfold rowsShape
  apply congrArg YoungDiagram.transpose
  apply eq_of_rows;intro j
  simpa only [columnShape_rowLen] using h.countP_eq (fun k => decide (j<k))

theorem rowsShape_append (v w : List ℕ) : rowsShape (v++w) = vAdd (rowsShape v) (rowsShape w) := by
  have h : (rowsShape (v++w)).transpose = (vAdd (rowsShape v) (rowsShape w)).transpose := by
    apply eq_of_rows;intro j
    simp only [rowLen_transpose,vAdd_col,rowsShape,colLen_transpose,columnShape_rowLen,List.countP_append]
  simpa only [transpose_transpose] using congrArg YoungDiagram.transpose h

def removeFour (u : List ℕ) : List ℕ := (((u.erase 4).erase 3).erase 2).erase 1

def finiteFourFits (i : Fin 55) : Bool :=
  decide (([4,3,2,1]++removeFour (finiteSourceRows i)).Perm (finiteSourceRows i))

theorem finiteFourFits_from_46 : ∀ i : Fin 55, 36 ≤ i.val → finiteFourFits i = true := by decide

private theorem finiteSource_rows_all (i : Fin 55) : (finiteSource i).rowLens=finiteSourceRows i := by
  have hp : ∀ j : Fin 55, ∀ k ∈ finiteSourceRows j, 0<k := by decide
  exact rowLens_ofRowLens_eq_self (hp i)

theorem finite_source_four_split {i : Fin 55} (h : finiteFourFits i = true) :
    ∃ β : YoungDiagram, β.card=i.val ∧ finiteSource i = vAdd (staircase 4) β := by
  have hs : rowsShape [4,3,2,1] = staircase 4 := by
    rw [staircase_four_eq_finiteSource,←finiteSource_zero_rows,rowsShape_rowLens]
  have he : finiteSource i = vAdd (staircase 4) (rowsShape (removeFour (finiteSourceRows i))) := calc
    finiteSource i = rowsShape (finiteSourceRows i) := by rw [←finiteSource_rows_all,rowsShape_rowLens]
    _ = rowsShape ([4,3,2,1]++removeFour (finiteSourceRows i)) := (rowsShape_perm (of_decide_eq_true h)).symm
    _ = _ := by rw [rowsShape_append,hs]
  refine ⟨_,?_,he⟩
  have hc := congrArg YoungDiagram.card he
  rw [finiteSource_card,vAdd_card,staircase_four_eq_finiteSource,finiteSource_card] at hc
  change i.val+10=10+_ at hc;omega

theorem finite_near_row_double {i : Fin 55} (hi : finiteFourFits i = true) (hp : 0 < i.val)
    {τ : YoungDiagram} (s : Tableau 10 τ) (hs : ExteriorRequired τ) :
    Both (finiteSource i) (hAdd τ (twoRow i.val 0)) := by
  obtain ⟨β,hβ,hd⟩ := finite_source_four_split hi
  let a := canonicalTableau (staircase 4) (show (staircase 4).card=10 by
    rw [staircase_four_eq_finiteSource,finiteSource_card];rfl)
  have h := (staircase_four_optimal a).double_required τ s hs
  have hb : Both (staircase 4) τ := fun p => by
    cases p <;> first | exact Occurs.from_one a s h.2 | exact Occurs.from_one a s h.1
  have hrow : (twoRow i.val 0).colLen 0=1 := by
    apply col_via_rows;intro k;rw [twoRow_row];split_ifs <;> omega
  let b := canonicalTableau β hβ
  let t := canonicalTableau (twoRow i.val 0) (twoRow_card (by omega))
  have e : SomeSign β (twoRow i.val 0) := SomeSign.of_ordinary b t (by
    rw [trivial_square_multiplicity b t hrow];decide)
  rw [hd];exact hb.vertical e

#print axioms finite_source_four_split
#print axioms finite_near_row_double
end
end KiwiLean.S0047
