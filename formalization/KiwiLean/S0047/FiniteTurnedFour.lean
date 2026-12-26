import KiwiLean.S0047.FiniteFourActual
import KiwiLean.S0047.FiniteFastCharacter

/-! A second packet direction for the residual four-row cases.
Turning only the residual source can reduce its peak multiplicity. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def TurnFits (i : Fin 55) (s w : List ℕ) (p : ℕ) : Prop :=
  let v := restRows i s
  (s++v).Perm (finiteSourceRows i) ∧ ConjugateTable v w ∧ 0 < w.sum ∧ p ≤ w.sum ∧
    ∀ x ∈ w, 0 < x ∧ x*w.count x ≤ p ∧ (x ≠ p → 3*(x*w.count x)+p ≤ w.sum+1)

instance (i : Fin 55) (s w : List ℕ) (p : ℕ) : Decidable (TurnFits i s w p) := by
  unfold TurnFits
  infer_instance

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem turned_four {i : Fin 55} {s w : List ℕ} {p : ℕ} {a b c d : ℕ}
    (seed : Both (rowsShape s) (four a b c d)) (h : b ≤ a) (k : c ≤ b) (l : d ≤ c)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 4)
    (top : μ.rowLen 1+a ≤ μ.rowLen 0+b)
    (mid : μ.rowLen 2+b ≤ μ.rowLen 1+c) (low : μ.rowLen 3+c ≤ μ.rowLen 2+d)
    (last : d ≤ μ.rowLen 3)
    (fit : TurnFits i s w p) (pw : p+a ≤ μ.rowLen 0) :
    Both (finiteSource i) μ := by
  let v := restRows i s
  let ν := four (μ.rowLen 0-a) (μ.rowLen 1-b) (μ.rowLen 2-c) (μ.rowLen 3-d)
  have E : hAdd (four a b c d) ν = μ := by
    apply eq_of_rows
    intro j
    unfold ν
    rw [hAdd_row,four_row h k l,
      four_row (by omega : μ.rowLen 1-b ≤ μ.rowLen 0-a) (by omega) (by omega)]
    by_cases small : j < 4
    · interval_cases j <;> simp <;> omega
    rw [rowLen_zero_of_height_le μ (by omega : μ.colLen 0 ≤ j)]
    split_ifs <;> omega
  obtain ⟨perm,turn,mass,le,data⟩ := fit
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
  have R : SomeSign (rowsShape w) ν := by
    apply four_peak_ordinary w (fun x hx => (data x hx).1) mass p le (fun x hx => (data x hx).2)
      (four_height ..) size
    rw [four_row (by omega) (by omega) (by omega),ite_eq_left rfl]
    omega
  have B : SomeSign (rowsShape v) ν := by
    obtain ⟨q,H⟩ := R
    rw [←source_turn turn] at H
    exact ⟨q,by simpa using H.source_transpose⟩
  have H := seed.vertical B
  rwa [S,E] at H

#print axioms turned_four
end
end KiwiLean.S0047.FiniteCore
