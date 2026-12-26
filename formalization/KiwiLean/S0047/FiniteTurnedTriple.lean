import KiwiLean.S0047.FiniteTripleActual

/-! Three-row capacity after transposing only the remaining source rows. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def TripleTurn (i : Fin 55) (s w : List ℕ) : Prop :=
  let v := restRows i s
  (s++v).Perm (finiteSourceRows i) ∧ ConjugateTable v w ∧ 0 < w.sum ∧
    ∀ x ∈ w, 0 < x ∧ 3*(x*w.count x) ≤ w.sum+1

instance (i : Fin 55) (s w : List ℕ) : Decidable (TripleTurn i s w) := by
  unfold TripleTurn
  infer_instance

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem turned_triple {i : Fin 55} {s w : List ℕ} {a b c : ℕ}
    (seed : Both (rowsShape s) (three a b c)) (h : b ≤ a) (k : c ≤ b)
    (fit : TripleTurn i s w) {μ : YoungDiagram}
    (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 3)
    (top : μ.rowLen 1+a ≤ μ.rowLen 0+b)
    (mid : μ.rowLen 2+b ≤ μ.rowLen 1+c) (low : c ≤ μ.rowLen 2) :
    Both (finiteSource i) μ := by
  let v := restRows i s
  let ν := three (μ.rowLen 0-a) (μ.rowLen 1-b) (μ.rowLen 2-c)
  have E : hAdd (three a b c) ν = μ := by
    apply eq_of_rows
    intro j
    rw [hAdd_row,three_row h k,show ν = three (μ.rowLen 0-a) (μ.rowLen 1-b) (μ.rowLen 2-c) from rfl,
      three_row (by omega : μ.rowLen 1-b ≤ μ.rowLen 0-a) (by omega)]
    by_cases small : j < 3
    · interval_cases j <;> simp <;> omega
    rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ j)]
    split_ifs <;> omega
  obtain ⟨perm,turn,mass,data⟩ := fit
  have S : vAdd (rowsShape s) (rowsShape v) = finiteSource i := by
    rw [←rowsShape_append,rowsShape_perm perm,source_as_rows]
  have size : ν.card = w.sum := by
    have H := congrArg YoungDiagram.card E
    have A := congrArg YoungDiagram.card S
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [hAdd_card,Y] at H
    rw [vAdd_card,finiteSource_card] at A
    have C : (rowsShape v).card = w.sum := by
      rw [←card_transpose,source_turn turn,rowsShape,card_transpose,columnShape_card]
    have K := (seed true).1
    omega
  have R := three_ordinary w (fun a ha => (data a ha).1) mass (fun a ha => (data a ha).2)
    (three_height ..) size
  have B : SomeSign (rowsShape v) ν := by
    obtain ⟨q,H⟩ := R
    rw [←source_turn turn] at H
    exact ⟨q,by simpa using H.source_transpose⟩
  have H := seed.vertical B
  rwa [S,E] at H

#print axioms turned_triple
end
end KiwiLean.S0047.FiniteCore
