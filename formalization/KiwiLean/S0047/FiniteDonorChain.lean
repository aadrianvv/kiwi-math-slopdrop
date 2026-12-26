import KiwiLean.S0047.FiniteDonorShift
import KiwiLean.S0047.FiniteShortTurn
import KiwiLean.S0047.FiniteShortNumerator

/-! A donor can be restored by any sequence of row insertions and
source transpositions. The target columns accumulate in one list. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def Route (j : Fin 55) (u w : List ℕ) : Prop :=
  (rowsShape u).card = j.val+10+(columnShape w).card ∧
  ∀ {ν : YoungDiagram}, Both (finiteSource j) ν →
    Both (rowsShape u) (hAdd (columnShape w) ν)

theorem Route.start (j : Fin 55) : Route j (finiteSourceRows j) [] := by
  constructor
  · rw [source_as_rows,finiteSource_card,columnShape_card]
    rfl
  intro ν H
  have E : hAdd (columnShape []) ν = ν := by
    apply eq_of_rows
    intro k
    simp [hAdd_row,columnShape_rowLen]
  rwa [E,source_as_rows]

theorem Route.step {j : Fin 55} {u w s a v y : List ℕ} (H : Route j u w)
    (A : SomeSign (rowsShape s) (columnShape a))
    (turn : (u++s).Perm v ∨ ShortTurn (u++s) v)
    (pack : (w++a).Perm y) : Route j v y := by
  have S : vAdd (rowsShape u) (rowsShape s) = rowsShape v ∨
      (vAdd (rowsShape u) (rowsShape s)).transpose = rowsShape v := by
    rw [←rowsShape_append]
    exact turn.imp rowsShape_perm (fun x => source_turn (short_turn x))
  have C : (rowsShape v).card = (rowsShape u).card + (rowsShape s).card := by
    rcases S with B|B
    · rw [←B,vAdd_card]
    rw [←B,card_transpose,vAdd_card]
  have E : hAdd (columnShape w) (columnShape a) = columnShape y := by
    apply eq_of_rows
    intro k
    rw [hAdd_row,columnShape_rowLen,columnShape_rowLen,columnShape_rowLen,←pack.countP_eq,
      List.countP_append]
  constructor
  · obtain ⟨_,L⟩ := A
    rw [C,H.1,L.1,←E,hAdd_card,Nat.add_assoc]
  intro ν B
  have T := (H.2 B).vertical A
  have Y : hAdd (hAdd (columnShape w) ν) (columnShape a) = hAdd (columnShape y) ν := by
    rw [←E]
    apply eq_of_rows
    intro k
    simp only [hAdd_row]
    omega
  rw [Y] at T
  rcases S with R|R
  · rwa [←R]
  rw [←R]
  exact fun q => (T q).source_transpose

theorem route_atom {n : ℕ} (s a v : List ℕ) (q : Bool)
    (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (turn : ShortTurn a v) (size : s.sum = n) (size' : v.sum = n)
    (check : 0 < shortNumerator n s v q) :
    SomeSign (rowsShape s) (columnShape a) := by
  let A := ofRowLens s sort
  let B := ofRowLens v turn.1
  have E : A.rowLens = s := rowLens_ofRowLens_eq_self pos
  have F : B.rowLens = v := rowLens_ofRowLens_eq_self turn.2.1
  have S : rowsShape s = A := by rw [←E,rowsShape_rowLens]
  have V : columnShape a = B := by
    have H := source_turn (short_turn turn)
    rw [rowsShape,transpose_transpose,←F,rowsShape_rowLens] at H
    exact H
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have D : B.card = n := by rw [←sum_rowLens_eq_card,F,size']
  let r := canonicalTableau A C
  let t := canonicalTableau B D
  rw [S,V]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,F,←short_numerator_eq]
  exact check

#print axioms Route.step
#print axioms route_atom
end
end KiwiLean.S0047.FiniteCore
