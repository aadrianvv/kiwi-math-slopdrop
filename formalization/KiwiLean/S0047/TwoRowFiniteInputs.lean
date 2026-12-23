import KiwiLean.S0047.TwoRowReduction
/-! Identifying the exact four finite coefficient inputs using row lists. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl

theorem rect_rows (h b : ℕ) (hb : 0<b) : (rect h b).rowLens=List.replicate h b := by
  apply List.ext_getElem
  · rw [YoungDiagram.length_rowLens,List.length_replicate,rect_col,ite_eq_left hb]
  intro i hi hj
  rw [YoungDiagram.get_rowLens,List.getElem_replicate,rect_row,ite_eq_left (by simpa only [List.length_replicate] using hj)]

theorem twoRow_rows {n j : ℕ} (hj : 0<j) (H : 2*j≤n) : (twoRow n j).rowLens=[n-j,j] := by
  have hh : (twoRow n j).colLen 0=2 := by
    apply col_via_rows; intro k; rw [twoRow_row]; split_ifs <;> omega
  rw [YoungDiagram.rowLens,hh]
  change [(twoRow n j).rowLen 0,(twoRow n j).rowLen 1] = _
  rw [twoRow_row,twoRow_row]
  simp; omega

/-- This finite interface is just two actual input square maps on degree ten and
two ordinary nonzero coefficients in degrees eight and twelve. -/
theorem boundary_with_finite_ranks
    (d : ∀ {μ : YoungDiagram} (t : Tableau 10 μ), μ.rowLens=[7,3] ∨ μ.rowLens=[5,5] →
      ∀ a : Tableau 10 (staircase 4), 0<signedMultiplicity a t true ∧ 0<signedMultiplicity a t false)
    (z₂ : ∀ {α μ : YoungDiagram} (a : Tableau 8 α) (t : Tableau 8 μ), α.rowLens=[4,4] → μ.rowLens=[4,4] →
      0<kronecker a a t)
    (z₃ : ∀ {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ), α.rowLens=[4,4,4] → μ.rowLens=[6,6] →
      0<kronecker a a t)
    (m : ℕ) (hm : 8≤m) {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (h₂ : μ.colLen 0≤2) (hj : 3≤μ.rowLen 1) (a : Tableau (staircase m).card (staircase m)) :
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  have seed (j : ℕ) (e : j=3 ∨ j=5) : Both (staircase 4) (twoRow 10 j) := by
    let a := canonicalTableau _ (show (staircase 4).card=10 by rw [staircase_card])
    let t := canonicalTableau _ (twoRow_card (n:=10) (j:=j) (by omega))
    have R : (twoRow 10 j).rowLens=[7,3] ∨ (twoRow 10 j).rowLens=[5,5] := by
      rw [twoRow_rows (by omega) (by omega)]; rcases e with rfl|rfl <;> decide
    obtain ⟨hp,hn⟩ := d t R a
    intro p
    cases p
    · exact Occurs.from_one a t hn
    · exact Occurs.from_one a t hp
  apply every_two_row_split_of_four_seeds (seed 3 (Or.inl rfl)) (seed 5 (Or.inr rfl)) _ _ m hm t h₂ hj a
  · let a := canonicalTableau _ (show (rect 2 4).card=8 by rw [rect_card])
    let t := canonicalTableau _ (twoRow_card (n:=8) (j:=4) (by decide))
    apply SomeSign.of_ordinary a t
    exact z₂ a t (by rw [rect_rows _ _ (by decide)]; rfl) (twoRow_rows (by decide) (by decide))
  · let a := canonicalTableau _ (show (rect 3 4).card=12 by rw [rect_card])
    let t := canonicalTableau _ (twoRow_card (n:=12) (j:=6) (by decide))
    apply SomeSign.of_ordinary a t
    exact z₃ a t (by rw [rect_rows _ _ (by decide)]; rfl) (twoRow_rows (by decide) (by decide))

#print axioms boundary_with_finite_ranks
end
end KiwiLean.S0047.Shape
