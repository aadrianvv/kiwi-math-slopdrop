import KiwiLean.S0047.FiniteTurnedFour

/-! A four-row residual can also be supported by checking its first
three prefix bounds directly. Separate the largest repeated row packet
from the common bound for every other packet. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram

theorem four_cut_ordinary (v : List ℕ) (positive : ∀ a ∈ v, 0 < a) (mass : 0 < v.sum)
    (peak cap₂ : ℕ)
    (bound : ∀ a ∈ v, a*v.count a ≤ peak ∧ (a ≠ peak → a*v.count a ≤ cap₂))
    {μ : YoungDiagram} (height : μ.colLen 0 ≤ 4) (size : μ.card = v.sum)
    (width : peak ≤ μ.rowLen 0)
    (mid : peak+cap₂ ≤ μ.rowLen 0 + μ.rowLen 1)
    (low : peak+2*cap₂ ≤ μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2) : SomeSign (rowsShape v) μ := by
  let C := columnShape v
  let a := canonicalTableau C (columnShape_card v)
  let t := canonicalTableau μ size
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_labelled (columnLengthWord a) mass
  have cap (i : ℕ) (small : i < θ.colLen 0) :
      ∃ k, (f k).val = i ∧ θ.rowLen i ≤ peak ∧
        (k.val+1 ≠ peak → θ.rowLen i ≤ cap₂) := by
    obtain ⟨k,eq,hk⟩ := hF ⟨i,small⟩
    refine ⟨k,congrArg Fin.val eq,?_⟩
    change θ.rowLen i = _ at hk
    rw [hk,column_frequency]
    let s := k.val+1
    have E : v.count s = C.transpose.rowLens.count s :=
      (columnShape_rows_permutation v positive).count_eq s
    rw [←E]
    by_cases hv : s ∈ v
    · exact bound s hv
    · simp [List.count_eq_zero_of_not_mem hv]
  have top : θ.rowLen 0 ≤ peak := by
    by_cases h : 0 < θ.colLen 0
    · obtain ⟨_,_,p,_⟩ := cap 0 h
      exact p
    rw [rowLen_zero_of_height_le θ (by omega)]; omega
  have second : θ.rowLen 1 ≤ cap₂ := by
    by_cases h : 1 < θ.colLen 0
    · obtain ⟨k,eq,_,p⟩ := cap 1 h
      by_cases small : k.val+1 ≠ peak
      · exact p small
      obtain ⟨l,eq',_,q⟩ := cap 0 (by omega)
      have ne : l.val+1 ≠ peak := by
        intro he
        have E : k = l := Fin.ext (by omega)
        rw [E,eq'] at eq
        contradiction
      have := q ne
      have := θ.rowLen_anti 0 1 (by decide)
      omega
    rw [rowLen_zero_of_height_le θ (by omega)]; omega
  have hd : Dominates μ θ := by
    intro k
    by_cases high : 4 ≤ k
    · rw [rowPrefix_eq_card μ (by omega),size,←hθ]
      exact rowPrefix_le_card _ _
    have L := θ.rowLen_anti 1 2 (by decide)
    interval_cases k <;> simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] <;> omega
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t
    (kronecker_pos_of_column_content a t θ (size.trans hθ.symm) hd f hf)
  exact ⟨p,hp.source_transpose⟩

#print axioms four_cut_ordinary
end
end KiwiLean.S0047.Shape

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def CutFits (i : Fin 55) (s w : List ℕ) (p q : ℕ) : Prop :=
  let v := restRows i s
  (s++v).Perm (finiteSourceRows i) ∧ (v = w ∨ ConjugateTable v w) ∧ 0 < w.sum ∧
    ∀ x ∈ w, 0 < x ∧ x*w.count x ≤ p ∧ (x ≠ p → x*w.count x ≤ q)

instance (i : Fin 55) (s w : List ℕ) (p q : ℕ) : Decidable (CutFits i s w p q) := by
  unfold CutFits
  infer_instance

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem cut_four {i : Fin 55} {s w : List ℕ} {p q : ℕ} {a b c d : ℕ}
    (seed : Both (rowsShape s) (four a b c d)) (h : b ≤ a) (k : c ≤ b) (l : d ≤ c)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 4)
    (top : μ.rowLen 1+a ≤ μ.rowLen 0+b)
    (mid : μ.rowLen 2+b ≤ μ.rowLen 1+c) (low : μ.rowLen 3+c ≤ μ.rowLen 2+d)
    (last : d ≤ μ.rowLen 3)
    (fit : CutFits i s w p q) (pw : p+a ≤ μ.rowLen 0)
    (pm : p+q+a+b ≤ μ.rowLen 0+μ.rowLen 1)
    (pl : p+2*q+a+b+c ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2) :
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
      rcases turn with T|T
      · change v = w at T
        rw [T,rowsShape,card_transpose,columnShape_card]
      rw [←card_transpose,source_turn T,rowsShape,card_transpose,columnShape_card]
    have K := (seed true).1
    omega
  have R : SomeSign (rowsShape w) ν := by
    apply four_cut_ordinary w (fun x hx => (data x hx).1) mass p q (fun x hx => (data x hx).2)
      (four_height ..) size
    all_goals
      simp only [four_row (by omega : μ.rowLen 1-b ≤ μ.rowLen 0-a)
        (by omega : μ.rowLen 2-c ≤ μ.rowLen 1-b) (by omega : μ.rowLen 3-d ≤ μ.rowLen 2-c)]
      split_ifs <;> omega
  have B : SomeSign (rowsShape v) ν := by
    rcases turn with T|turn
    · change v = w at T
      rwa [T]
    obtain ⟨q,H⟩ := R
    rw [←source_turn turn] at H
    exact ⟨q,by simpa using H.source_transpose⟩
  have H := seed.vertical B
  rwa [S,E] at H

#print axioms cut_four
end
end KiwiLean.S0047.FiniteCore
