import KiwiLean.S0047.FinitePeakFrequency
import KiwiLean.S0047.FiniteTripleTransfer

/-! Four-row transfer with two residual tests. A seed consuming
the full last row reduces to three rows, while a two-column
rectangle leaves a four-row remainder with one large packet. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def four (a b c d : ℕ) := hAdd (three (a-d) (b-d) (c-d)) (rect 4 d)

theorem four_row {a b c d : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (i : ℕ) :
    (four a b c d).rowLen i =
      if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else 0 := by
  rw [four,hAdd_row,rect_row,three_row (by omega : b-d ≤ a-d) (by omega)]
  split_ifs <;> omega

theorem four_height (a b c d : ℕ) : (four a b c d).colLen 0 ≤ 4 := by
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (show (4,0) ∈ four a b c d from mem_iff_lt_colLen.mpr h)
  simp [four,three,hAdd_row,rect_row] at H

theorem four_rows {a b c d : ℕ} (h : b ≤ a) (k : c ≤ b) (l : d ≤ c) (p : 0 < d) :
    (four a b c d).rowLens = [a,b,c,d] := by
  have E : (four a b c d).colLen 0 = 4 := by
    refine le_antisymm (four_height ..) ?_
    exact mem_iff_lt_colLen.mp (show (3,0) ∈ four a b c d from mem_iff_lt_rowLen.mpr
      (by simpa [four_row h k l] using p))
  unfold rowLens
  rw [E,show List.range 4 = [0,1,2,3] by decide]
  simp [four_row h k l]

def PeakFits (i : Fin 55) (s : List ℕ) (p : ℕ) : Prop :=
  let v := restRows i s
  (s++v).Perm (finiteSourceRows i) ∧ 0 < v.sum ∧ p ≤ v.sum ∧
    ∀ x ∈ v, 0 < x ∧ x*v.count x ≤ p ∧ (x ≠ p → 3*(x*v.count x)+p ≤ v.sum+1)

instance (i : Fin 55) (s : List ℕ) (p : ℕ) : Decidable (PeakFits i s p) := by
  unfold PeakFits
  infer_instance

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem four_transfer {i : Fin 55} {s : List ℕ} {a b c d : ℕ}
    (seed : Both (rowsShape s) (four a b c d)) (h : b ≤ a) (k : c ≤ b) (l : d ≤ c)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 4)
    (top : μ.rowLen 1+a ≤ μ.rowLen 0+b)
    (mid : μ.rowLen 2+b ≤ μ.rowLen 1+c) (low : μ.rowLen 3+c ≤ μ.rowLen 2+d)
    (last : d ≤ μ.rowLen 3)
    (fit : ThreeFits i s ∧ μ.rowLen 3 = d ∨ ∃ p, PeakFits i s p ∧ p+a ≤ μ.rowLen 0) :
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
  have perm : (s++v).Perm (finiteSourceRows i) := by
    rcases fit with ⟨A,_⟩|⟨_,A,_⟩ <;> exact A.1
  have S : vAdd (rowsShape s) (rowsShape v) = finiteSource i := by
    rw [←rowsShape_append,rowsShape_perm perm,source_as_rows]
  have size : ν.card = v.sum := by
    have H := congrArg YoungDiagram.card E
    have A := congrArg YoungDiagram.card S
    have Y : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
    rw [hAdd_card,Y] at H
    rw [vAdd_card,finiteSource_card] at A
    have C : (rowsShape v).card = v.sum := by rw [rowsShape,card_transpose,columnShape_card]
    have K := (seed true).1
    omega
  have R : SomeSign (rowsShape v) ν := by
    rcases fit with ⟨⟨_,mass,data⟩,eq⟩|⟨p,⟨_,mass,le,data⟩,pw⟩
    · apply three_ordinary v (fun a ha => (data a ha).1) mass (fun a ha => (data a ha).2) _ size
      by_contra! high
      have H := mem_iff_lt_rowLen.mp (show (3,0) ∈ ν from mem_iff_lt_colLen.mpr high)
      simp [ν,four,three,hAdd_row,rect_row,eq] at H
    · apply four_peak_ordinary v (fun a ha => (data a ha).1) mass p le (fun a ha => (data a ha).2)
        (four_height ..) size
      rw [four_row (by omega) (by omega) (by omega),ite_eq_left rfl]
      omega
  have H := seed.vertical R
  rwa [S,E] at H

#print axioms four_transfer
end
end KiwiLean.S0047.FiniteCore
