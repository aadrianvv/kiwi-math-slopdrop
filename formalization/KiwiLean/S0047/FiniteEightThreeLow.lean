import KiwiLean.S0047.FiniteTwistTable34

/-! Below the four-row crossing threshold at degree 42 the sorted
tail meets every slot cut. Only the leading five entries are tested. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 35000

def loadsThree : List ℕ := [10,8,3,3,3,2,2,2,2,1]

theorem low_three_table : ∀ x ∈ List.range 12, 5 ≤ x →
    ∀ y ∈ List.range (x+1), x ≤ y+3 →
    ∀ z ∈ List.range (y+1), ∀ u ∈ List.range (z+1),
    ∀ v ∈ List.range (u+1), 0 < v → x+y+z+u ≤ 19 →
      ∀ t ∈ List.range x,
      exactCutBound loadsThree t ≤ min t (x-3)+min t y+min t (z-1)+min t (u-1)+min t (v-1)+
        concentrated v (min t v) (42-(x+y+z+u+v)) := by decide +kernel

theorem low_three_rank {x y z u v : ℕ} (l : List ℕ)
    (size : x+y+z+u+v+l.sum = 42) (wide : 5 ≤ x) (thin : x ≤ y+3)
    (hi : y ≤ x) (mid : z ≤ y) (lo : u ≤ z)
    (vl : v ≤ u) (pos : 0 < v) (bound : ∀ i ∈ l, i ≤ v) (small : x+y+z+u ≤ 19)
    :
    Rank loadsThree 3 x y (z::u::v::l) := by
  intro t ht
  have H := low_three_table x (List.mem_range.mpr (by omega)) wide y (List.mem_range.mpr (by omega))
    thin z (List.mem_range.mpr (by omega)) u (List.mem_range.mpr (by omega))
    v (List.mem_range.mpr (by omega)) pos small t ht
  have clip := clipped_finset (univ : Finset (Fin l.length)) l.get pos (min_le_right t v)
    (fun j _=>bound _ (l.get_mem j))
    (by rw [Demand.sum_get];omega : 42-(x+y+z+u+v) ≤ ∑j,l.get j)
  have cut : concentrated v (min t v) (42-(x+y+z+u+v)) ≤ ∑j : Fin l.length,min t (l.get j) := by
    refine clip.trans (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    rw [min_assoc,min_eq_right (bound _ (l.get_mem j))]
  change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
    ∑ j : Fin (l.length+3), min t ((z::u::v::l).get j-slimShort 3 j)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have notlow (i : ℕ) : ¬ i+1+1+1 < 3 := by omega
  have two (i : ℕ) : 2 % (i + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [notlow,two,slimA,slimB,show x ≠ 2 by omega,slimShort]
  have tail : (∑j : Fin l.length,min t (l.get j)) = (l.map (min t)).sum := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l (min t))
  omega

theorem low_three {μ : YoungDiagram} (area : μ.card = 42) (height : 7 ≤ μ.colLen 0)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (small : rowPrefix μ 4 ≤ 19)
    :
    Both (finiteSource 32) μ := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (5+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::μ.rowLen 4::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have mass := μ.sum_rowLens_eq_card
  rw [rows,area] at mass
  simp only [List.sum_cons] at mass
  have bound : ∀ i ∈ l, i ≤ μ.rowLen 4 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.rowLen_anti _ _ (by omega)
  apply Frame.transfer valid42.2.1 area height rows (by omega)
  · change 2 < slimA (μ.rowLen 0)
    rw [slimA,ite_eq_right (by omega : μ.rowLen 0 ≠ 2)]
    decide
  left
  exact low_three_rank l (by omega) wide thin (μ.rowLen_anti _ _ (by decide)) (μ.rowLen_anti _ _ (by decide))
    (μ.rowLen_anti _ _ (by decide)) (μ.rowLen_anti _ _ (by decide))
    (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr
      (by omega : 4 < μ.colLen 0))) bound
    (by simpa only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] using small)

#print axioms low_three
end
end KiwiLean.S0047.FiniteCore.Eight
