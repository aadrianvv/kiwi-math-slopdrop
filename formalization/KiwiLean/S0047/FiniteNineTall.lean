import KiwiLean.S0047.FiniteNineChord

/-! A tall second or third column forces all the rank inequalities
for the finite allocation at 47. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2000000

theorem clip_rows (μ : YoungDiagram) (k : ℕ) :
    rowPrefix μ.transpose k = clipped μ.rowLens k := by
  have E := rowsum_columns μ.rowLens k
  rw [show columnShape μ.rowLens = μ.transpose by
    simpa only [transpose_transpose] using original_columns μ.transpose] at E
  exact E

theorem clip_rank {x y z : ℕ} (l : List ℕ) (X : 6 ≤ x)
    (H : ∀ t,exactCutBound table47.split.ds t ≤ clipped ((x-3)::y::(z-1)::l) t) :
    Rank table47.split.ds 1 x y (z::l) := by
  intro t _
  have E := H t
  change _ ≤ min t (x-3)+(min t y+(min t (z-1)+clipped l t)) at E
  have tail : (∑j : Fin l.length,min t (l.get j)) = clipped l t := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l (min t))
  change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
    ∑ j : Fin (l.length+1), min t ((z::l).get j-slimShort 1 j)
  rw [Fin.sum_univ_succ]
  simp [slimA,slimB,show x ≠ 2 by omega,slimShort]
  unfold clipped at E tail
  omega

theorem tall {μ : YoungDiagram} (area : μ.card = 47)
    (wide : 6 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (excess : 28 ≤ μ.colLen 0+μ.colLen 1 ∨ 13 ≤ μ.colLen 2) :
    Both (finiteSource 37) μ := by
  have A := μ.colLen_anti 0 1 (by decide)
  have B := μ.colLen_anti 1 2 (by decide)
  have height : 7 ≤ μ.colLen 0 := by omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (3+i))
  let x := μ.rowLen 0
  let y := μ.rowLen 1
  let z := μ.rowLen 2
  have rows : μ.rowLens = x::y::z::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  change 6 ≤ x at wide
  change x ≤ y+1 at thin
  have below : y ≤ x := μ.rowLen_anti 0 1 (by decide)
  have Z : 0 < z := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))
  have bound : ∀ i ∈ z::l, i ≤ y := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.rowLen_anti _ _ (by omega)
  have load : ∀ i ∈ (x-3)::y::(z-1)::l, i ≤ y := by
    simp only [List.forall_mem_cons] at bound ⊢
    exact ⟨by omega,le_rfl,by omega,bound.2⟩
  have mass := μ.sum_rowLens_eq_card
  rw [area,rows] at mass
  simp only [List.sum_cons] at mass
  have P := clip_rows μ 1
  have Q := clip_rows μ 2
  have R := clip_rows μ 3
  rw [rows] at P Q R
  simp only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose,zero_add] at P Q R
  have width (k : ℕ) : clipped (x::y::z::l) k+x+y ≤ 47+2*k := by
    change min k x+(min k y+clipped (z::l) k)+x+y ≤ _
    have L := clip_le (z::l) k
    rw [List.sum_cons] at L
    omega
  have loss (k : ℕ) (h : k ≤ 2) : clipped (x::y::z::l) k ≤
      clipped ((x-3)::y::(z-1)::l) k+1 := by
    change min k x+(min k y+(min k z+clipped l k)) ≤ min k (x-3)+(min k y+(min k (z-1)+clipped l k))+1
    omega
  apply Frame.transfer valid47.2.1 area height rows (by omega)
  · change 2 < slimA x
    rw [slimA,ite_eq_right (by omega : x ≠ 2)]
    decide
  left
  apply clip_rank l wide
  apply rank_chord
  · simp only [List.sum_cons];omega
  · have := loss 1 (by decide)
    omega
  have L := loss 2 (by decide)
  rcases excess with U|U
  · have := width 2
    exact Or.inl ⟨by omega,fun i hi => (load i hi).trans (by omega)⟩
  have := width 3
  exact Or.inr ⟨by omega,fun i hi => (load i hi).trans (by omega)⟩

#print axioms tall
end
end KiwiLean.S0047.FiniteCore.Nine
