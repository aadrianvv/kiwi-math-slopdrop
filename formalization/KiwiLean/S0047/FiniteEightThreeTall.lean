import KiwiLean.S0047.FiniteNineTall
import KiwiLean.S0047.FiniteTwistTable34

/-! The two-slot estimate with three singleton reservations. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 35000

open Nine

theorem rank_three {l : List ℕ} (size : l.sum = 36) (one : 10 ≤ clipped l 1)
    (bands : (25 ≤ clipped l 2 ∧ ∀ i ∈ l, i ≤ 9) ∨ (18 ≤ clipped l 2 ∧ ∀ i ∈ l, i ≤ 8))
    (t : ℕ) : exactCutBound table42.split.ds t ≤ clipped l t := by
  by_cases large : 10 ≤ t
  · have H : ∀ i ∈ l, i ≤ t := by
      intro i hi
      rcases bands with B|B
      · exact (B.2 i hi).trans (by omega)
      exact (B.2 i hi).trans (by omega)
    rw [clip_eq H,size]
    have K : (sortHigh table42.split.ds).length = 10 := by decide +kernel
    have top : exactCutBound table42.split.ds t = 36 := by
      by_cases eq : t = 10
      · subst t
        decide +kernel
      unfold exactCutBound exactCutThreshold
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table42.split.ds).length ≤ t-1)]
      change 0*t+(table42.split.ds.map (· - 0)).sum = 36
      rw [Nat.zero_mul]
      decide +kernel
    exact top.le
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  rcases bands with B|B
  · have H := chord (t:=t) (by omega) (by omega) B.2
    have J := Nat.mul_le_mul_left (9-t) B.1
    have K : ∀ t ∈ List.range 10, 2 ≤ t →
        7*exactCutBound table42.split.ds t ≤ (9-t)*25+(t-2)*36 := by decide +kernel
    have E := K t (List.mem_range.mpr (by omega)) (by omega)
    rw [size] at H
    omega
  by_cases hi : t ≤ 8
  · have H := chord (t:=t) (by omega) hi B.2
    have J := Nat.mul_le_mul_left (8-t) B.1
    have K : ∀ t ∈ List.range 9, 2 ≤ t →
        6*exactCutBound table42.split.ds t ≤ (8-t)*18+(t-2)*36 := by decide +kernel
    have E := K t (List.mem_range.mpr (by omega)) (by omega)
    rw [size] at H
    omega
  rw [clip_eq (fun i h => (B.2 i h).trans (by omega)),size]
  have K : ∀ t ∈ List.range 10, exactCutBound table42.split.ds t ≤ 36 := by decide +kernel
  exact K t (List.mem_range.mpr (by omega))

theorem clip_three {x y z u v : ℕ} (l : List ℕ) (X : 5 ≤ x)
    (H : ∀ t,exactCutBound table42.split.ds t ≤ clipped ((x-3)::y::(z-1)::(u-1)::(v-1)::l) t) :
    Rank table42.split.ds 3 x y (z::u::v::l) := by
  intro t _
  have E := H t
  change _ ≤ min t (x-3)+(min t y+(min t (z-1)+(min t (u-1)+(min t (v-1)+clipped l t)))) at E
  have tail : (∑j : Fin l.length,min t (l.get j)) = clipped l t := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l (min t))
  change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
    ∑ j : Fin (l.length+3), min t ((z::u::v::l).get j-slimShort 3 j)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have notlow (i : ℕ) : ¬ i+1+1+1 < 3 := by omega
  have two (i : ℕ) : 2 % (i + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [notlow,two,slimA,slimB,show x ≠ 2 by omega,slimShort]
  unfold clipped at E tail
  omega

theorem large_three {μ : YoungDiagram} (area : μ.card = 42)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (excess : 28 ≤ μ.colLen 0+μ.colLen 1 ∨ 31 ≤ μ.colLen 0+μ.colLen 1+μ.colLen 2) :
    Both (finiteSource 32) μ := by
  have A := μ.colLen_anti 0 1 (by decide)
  have B := μ.colLen_anti 1 2 (by decide)
  have height : 7 ≤ μ.colLen 0 := by omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (5+i))
  let x := μ.rowLen 0
  let y := μ.rowLen 1
  let z := μ.rowLen 2
  let u := μ.rowLen 3
  let v := μ.rowLen 4
  have rows : μ.rowLens = x::y::z::u::v::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  change 5 ≤ x at wide
  change x ≤ y+3 at thin
  have below : y ≤ x := μ.rowLen_anti 0 1 (by decide)
  have Z : 0 < z := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))
  have U : 0 < u := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 3 < μ.colLen 0))
  have V : 0 < v := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen 0))
  have bound : ∀ i ∈ z::u::v::l, i ≤ y := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    · exact μ.rowLen_anti _ _ (by decide)
    · exact μ.rowLen_anti _ _ (by decide)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.rowLen_anti _ _ (by omega)
  have load : ∀ i ∈ (x-3)::y::(z-1)::(u-1)::(v-1)::l, i ≤ y := by
    simp only [List.forall_mem_cons] at bound ⊢
    exact ⟨by omega,le_rfl,by omega,by omega,by omega,bound.2.2.2⟩
  have mass := μ.sum_rowLens_eq_card
  rw [area,rows] at mass
  simp only [List.sum_cons] at mass
  have P := clip_rows μ 1
  have Q := clip_rows μ 2
  have R := clip_rows μ 3
  rw [rows] at P Q R
  simp only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose,zero_add] at P Q R
  have width (k : ℕ) : clipped (x::y::z::u::v::l) k+x+y ≤ 42+2*k := by
    change min k x+(min k y+clipped (z::u::v::l) k)+x+y ≤ _
    have L := clip_le (z::u::v::l) k
    simp only [List.sum_cons] at L
    omega
  have loss (k : ℕ) (h : k ≤ 2) : clipped (x::y::z::u::v::l) k ≤
      clipped ((x-3)::y::(z-1)::(u-1)::(v-1)::l) k+3 := by
    change min k x+(min k y+(min k z+(min k u+(min k v+clipped l k)))) ≤ min k (x-3)+(min k y+(min k (z-1)+(min k (u-1)+(min k (v-1)+clipped l k))))+3
    omega
  apply Frame.transfer valid42.2.1 area height rows (by omega)
  · change 2 < slimA x
    rw [slimA,ite_eq_right (by omega : x ≠ 2)]
    decide
  left
  apply clip_three l wide
  apply rank_three
  · simp only [List.sum_cons];omega
  · have := loss 1 (by decide)
    by_cases heavy : 13 ≤ μ.colLen 0
    · omega
    have large : 2 < v := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen 2))
    have L : v ≤ u := μ.rowLen_anti _ _ (by decide)
    have M : u ≤ z := μ.rowLen_anti _ _ (by decide)
    unfold clipped at P ⊢
    simp only [List.map_cons,List.sum_cons] at P ⊢
    omega
  have L := loss 2 (by decide)
  rcases excess with G|G
  · have := width 2
    exact Or.inl ⟨by omega,fun i hi => (load i hi).trans (by omega)⟩
  have := width 3
  exact Or.inr ⟨by omega,fun i hi => (load i hi).trans (by omega)⟩

#print axioms large_three
end
end KiwiLean.S0047.FiniteCore.Eight
