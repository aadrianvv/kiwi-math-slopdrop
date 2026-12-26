import KiwiLean.S0047.FiniteNineTall
import KiwiLean.S0047.FiniteTwistTable34

/-! A tall second or third column forces all the rank inequalities
for the finite allocation at 38. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2000000

open Nine

theorem sufficient {l : List ℕ} (size : l.sum = 34) (one : 9 ≤ clipped l 1)
    (two : 19 ≤ clipped l 2) (bound : ∀ i ∈ l, i ≤ 9)
    (t : ℕ) : exactCutBound table38.split.ds t ≤ clipped l t := by
  by_cases large : 9 ≤ t
  · rw [clip_eq (fun i hi => (bound i hi).trans large),size]
    have K : (sortHigh table38.split.ds).length = 10 := by decide +kernel
    by_cases small : t ≤ 10
    · have X : ∀ t ∈ List.range 11, exactCutBound table38.split.ds t ≤ 34 := by decide +kernel
      exact X t (List.mem_range.mpr (by omega))
    unfold exactCutBound exactCutThreshold
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table38.split.ds).length ≤ t-1)]
    change 0*t+(table38.split.ds.map (· - 0)).sum ≤ 34
    rw [Nat.zero_mul]
    decide +kernel
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  have H := chord (t:=t) (by omega) (by omega : t ≤ 9) bound
  have J := Nat.mul_le_mul_left (9-t) two
  have K : ∀ t ∈ List.range 9, 2 ≤ t →
      7*exactCutBound table38.split.ds t ≤ (9-t)*19+(t-2)*34 := by decide +kernel
  have E := K t (List.mem_range.mpr (by omega)) (by omega)
  rw [size] at H
  omega

theorem clip_rank {x y z : ℕ} (l : List ℕ) (X : 5 ≤ x)
    (H : ∀ t,exactCutBound table38.split.ds t ≤ clipped ((x-3)::y::(z-1)::l) t) :
    Rank table38.split.ds 1 x y (z::l) := by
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

theorem tall {μ : YoungDiagram} (area : μ.card = 38)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (excess : 24 ≤ μ.colLen 0+μ.colLen 1 ∨ 10 ≤ μ.colLen 2) :
    Both (finiteSource 28) μ := by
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
  change 5 ≤ x at wide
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
  have width (k : ℕ) : clipped (x::y::z::l) k+x+y ≤ 38+2*k := by
    change min k x+(min k y+clipped (z::l) k)+x+y ≤ _
    have L := clip_le (z::l) k
    rw [List.sum_cons] at L
    omega
  have loss (k : ℕ) (h : k ≤ 2) : clipped (x::y::z::l) k ≤
      clipped ((x-3)::y::(z-1)::l) k+1 := by
    change min k x+(min k y+(min k z+clipped l k)) ≤ min k (x-3)+(min k y+(min k (z-1)+clipped l k))+1
    omega
  apply Frame.transfer valid38.2.1 area height rows (by omega)
  · change 2 < slimA x
    rw [slimA,ite_eq_right (by omega : x ≠ 2)]
    decide
  left
  apply clip_rank l wide
  apply sufficient
  · simp only [List.sum_cons];omega
  · have := loss 1 (by decide)
    omega
  · have L := loss 2 (by decide)
    omega
  have := width 2
  have := width 3
  exact fun i hi => (load i hi).trans (by omega)

#print axioms tall
end
end KiwiLean.S0047.FiniteCore.Eight
