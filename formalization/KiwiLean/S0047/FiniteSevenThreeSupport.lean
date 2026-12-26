import KiwiLean.S0047.FiniteUniversalPeel
import KiwiLean.S0047.FiniteSevenTwins
import KiwiLean.S0047.FiniteSevenThreePredicate

namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape Finset
set_option maxHeartbeats 1500000

attribute [local irreducible] candidate signedMultiplicity staircase in
theorem paired_sound {n : ℕ}
    (T : Tableau n (candidate 7 1 1)) {μ : YoungDiagram} (V : Tableau n μ)
    {d h : ℕ} {L : List (ℕ×ℕ)} (H : Paired μ.rowLens d h L) :
    Both (candidate 7 1 1) μ := by
  unfold Paired at H
  dsimp only at H
  obtain ⟨du,dp,target,rows,peak,third,wide,other,skip,band,mass,limit⟩ := H
  refine twins (r:=3) le_rfl rfl (by decide) du dp T V L ?_ ?_ ?_ (L.map Prod.snd).tail.tail ?_ mass limit
  · apply YoungDiagram.equivListRowLens.injective
    apply Subtype.ext
    change (columnShape (total L)).rowLens = μ.rowLens
    rw [profile_eq target,rows]
  · unfold Cut.RegularCyclicShape
    refine ⟨mem_iff_lt_rowLen.mpr ?_,mem_iff_lt_rowLen.mpr ?_,?_⟩
    · rw [inn,columnShape_rowLen];exact third
    · rw [inn,columnShape_rowLen];exact wide
    rcases other with P|P
    · left
      apply mem_iff_lt_rowLen.mpr
      rw [inn,columnShape_rowLen]
      exact P
    right
    rw [inn,columnShape_rowLen]
    exact P
  · rw [inn,profile_eq peak]
    exact skip
  exact congrArg columnShape band


theorem rank3_sound {x y : ℕ} {l : List ℕ} (wide : 5 ≤ x) (ok : rank3 x y l = true) :
    Rank table34.split.ds 3 x y l := by
  match l with
  | [] | [_] | [_,_] => contradiction
  | z::u::v::zs =>
    intro t ht
    rw [rank3,List.all_eq_true] at ok
    have H := of_decide_eq_true (ok t ht)
    change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
      ∑ j : Fin (zs.length+3), min t ((z::u::v::zs).get j-slimShort 3 j)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have notlow (i : ℕ) : ¬ i+1+1+1 < 3 := by omega
    have two (i : ℕ) : 2 % (i + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [notlow,two,slimA,slimB,show x ≠ 2 by omega,slimShort]
    have tail : (∑j : Fin zs.length,min t (zs.get j)) = (zs.map (min t)).sum := by
      rw [←List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map zs (min t))
    omega

def Compact : Prop :=
  ∀ c ∈ closeColumns, Both (rowsShape (finiteSourceRows 24)) (columnShape c)

attribute [local irreducible] finiteSource signedMultiplicity in
theorem listed_sound (base : Compact) {μ : YoungDiagram} {k : ℕ} (H : Listed μ.rowLens k) :
    Both (finiteSource 24) μ := by
  obtain ⟨le,peak,rows⟩ := H
  have E : columnShape (closeColumns[k]!) = μ := by
    apply YoungDiagram.equivListRowLens.injective
    apply Subtype.ext
    exact (profile_eq peak).trans rows
  rw [←E,←source_as_rows]
  apply base
  rw [getElem!_pos closeColumns k le]
  exact List.getElem_mem _

#print axioms paired_sound
#print axioms rank3_sound
#print axioms listed_sound
end
end KiwiLean.S0047.FiniteCore.Seven
