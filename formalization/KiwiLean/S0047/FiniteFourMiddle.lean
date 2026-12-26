import KiwiLean.S0047.FiniteFourTall

/-! The second and third clipping constraints cover the remaining
height-eleven and taller diagrams with at least six long rows. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2000000

open Nine

theorem chord3 {u t : ℕ} (lo : 3 ≤ t) (hi : t ≤ u)
    {l : List ℕ} (bound : ∀ i ∈ l, i ≤ u) :
    (u-t)*clipped l 3+(t-3)*l.sum ≤ (u-3)*clipped l t := by
  induction l with
  | nil => simp [clipped]
  | cons x l ih =>
    have H := ih (fun i hi=>bound i (by simp [hi]))
    have X := bound x (by simp)
    have h : (u-t)*min 3 x+(t-3)*x ≤ (u-3)*min t x := by
      by_cases small : x ≤ t
      · rw [min_eq_right small]
        have := Nat.mul_le_mul_left (u-t) (min_le_right 3 x)
        have E : u-3 = (u-t)+(t-3) := by omega
        rw [E,Nat.add_mul]
        omega
      rw [min_eq_left (by omega : t ≤ x),min_eq_left (by omega : 3 ≤ x)]
      have := Nat.mul_le_mul_left (t-3) X
      have E : (u-t)*3+(t-3)*u=(u-3)*t := by
        have A : u = (u-t)+t := by omega
        have B : t = (t-3)+3 := by omega
        have C : u-3 = (u-t)+(t-3) := by omega
        nlinarith
      omega
    change (u-t)*(min 3 x+clipped l 3)+(t-3)*(x+l.sum) ≤ (u-3)*(min t x+clipped l t)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega

theorem sufficient19 {l : List ℕ} (size : l.sum = 37) (one : 11 ≤ clipped l 1)
    (two : 19 ≤ clipped l 2) (bound : ∀ i ∈ l, i ≤ 8)
    (t : ℕ) : exactCutBound table44.split.ds t ≤ clipped l t := by
  by_cases large : 8 ≤ t
  · rw [clip_eq (fun i hi => (bound i hi).trans large),size]
    have K : (sortHigh table44.split.ds).length = 10 := by decide +kernel
    by_cases small : t ≤ 10
    · have X : ∀ t ∈ List.range 11, exactCutBound table44.split.ds t ≤ 37 := by decide +kernel
      exact X t (List.mem_range.mpr (by omega))
    unfold exactCutBound exactCutThreshold
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table44.split.ds).length ≤ t-1)]
    change 0*t+(table44.split.ds.map (· - 0)).sum ≤ 37
    rw [Nat.zero_mul]
    decide +kernel
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  have H := chord (t:=t) (by omega) (by omega : t ≤ 8) bound
  have J := Nat.mul_le_mul_left (8-t) two
  have K : ∀ t ∈ List.range 8, 2 ≤ t →
      6*exactCutBound table44.split.ds t ≤ (8-t)*19+(t-2)*37+5 := by decide +kernel
  have E := K t (List.mem_range.mpr (by omega)) (by omega)
  rw [size] at H
  omega

theorem sufficient23 {l : List ℕ} (size : l.sum = 37) (one : 11 ≤ clipped l 1)
    (two : 19 ≤ clipped l 2) (three : 23 ≤ clipped l 3) (bound : ∀ i ∈ l, i ≤ 9)
    (t : ℕ) : exactCutBound table44.split.ds t ≤ clipped l t := by
  by_cases large : 9 ≤ t
  · rw [clip_eq (fun i hi => (bound i hi).trans large),size]
    have K : (sortHigh table44.split.ds).length = 10 := by decide +kernel
    by_cases small : t ≤ 10
    · have X : ∀ t ∈ List.range 11, exactCutBound table44.split.ds t ≤ 37 := by decide +kernel
      exact X t (List.mem_range.mpr (by omega))
    unfold exactCutBound exactCutThreshold
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table44.split.ds).length ≤ t-1)]
    change 0*t+(table44.split.ds.map (· - 0)).sum ≤ 37
    rw [Nat.zero_mul]
    decide +kernel
  by_cases small : t ≤ 2
  · rcases (by omega : t=0 ∨ t=1 ∨ t=2) with rfl|rfl|rfl
    · exact Nat.zero_le _
    · exact one
    exact two
  have H := chord3 (t:=t) (by omega) (by omega : t ≤ 9) bound
  have J := Nat.mul_le_mul_left (9-t) three
  have K : ∀ t ∈ List.range 9, 3 ≤ t →
      6*exactCutBound table44.split.ds t ≤ (9-t)*23+(t-3)*37+5 := by decide +kernel
  have E := K t (List.mem_range.mpr (by omega)) (by omega)
  rw [size] at H
  omega

theorem middle {μ : YoungDiagram} (area : μ.card = 44)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (zlim : μ.rowLen 1 ≤ μ.rowLen 2+3) (vlim : μ.rowLen 2 ≤ μ.rowLen 3+1)
    (ht : 11 ≤ μ.colLen 0) (double : 19 ≤ μ.colLen 0+μ.colLen 1)
    (triple : 6 ≤ μ.colLen 2) :
    Both (finiteSource 34) μ := by
  have A := μ.colLen_anti 0 1 (by decide)
  have B := μ.colLen_anti 1 2 (by decide)
  have height : 7 ≤ μ.colLen 0 := by omega
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ μ.colLen 0)
  let l := (List.range k).map (fun i => μ.rowLen (6+i))
  let x := μ.rowLen 0
  let y := μ.rowLen 1
  let z := μ.rowLen 2
  let v := μ.rowLen 3
  let p := μ.rowLen 4
  let q := μ.rowLen 5
  have rows : μ.rowLens = x::y::z::v::p::q::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  change 5 ≤ x at wide
  change x ≤ y+1 at thin
  have below : y ≤ x := μ.rowLen_anti 0 1 (by decide)
  have Z : 0 < z := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 0))
  have bound : ∀ i ∈ z::v::p::q::l, i ≤ y := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    rcases List.mem_cons.mp hi with rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    rcases List.mem_cons.mp hi with rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    rcases List.mem_cons.mp hi with rfl|hi
    · exact μ.rowLen_anti _ _ (by decide)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.rowLen_anti _ _ (by omega)
  have load : ∀ i ∈ (x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l, i ≤ y := by
    simp only [List.forall_mem_cons] at bound ⊢
    exact ⟨by omega,le_rfl,by omega,by omega,by omega,by omega,bound.2.2.2.2⟩
  have ppos : 0 < p := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen 0))
  have qpos : 0 < q := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 5 < μ.colLen 0))
  have mass := μ.sum_rowLens_eq_card
  rw [area,rows] at mass
  simp only [List.sum_cons] at mass
  have P := clip_rows μ 1
  have Q := clip_rows μ 2
  have R := clip_rows μ 3
  rw [rows] at P Q R
  simp only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose,zero_add] at P Q R
  apply Frame.transfer valid44.2.1 area height rows (by omega)
  · change 2 < slimA x
    rw [slimA,ite_eq_right (by omega : x ≠ 2)]
    decide
  left
  apply clip_rank l wide
  have M : ((x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l).sum = 37 := by
    have V : 0 < v := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 3 < μ.colLen 0))
    simp only [List.sum_cons];omega
  have noloss (k : ℕ) (h : k ≤ 2) (hc : 5 < μ.colLen k) :
      clipped (x::y::z::v::p::q::l) k ≤ clipped ((x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l) k := by
    have v' : k < v := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 3 < μ.colLen k))
    have z' : k < z := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen k))
    have p' : k < p := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen k))
    have q' : k < q := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc)
    change min k x+(min k y+(min k z+(min k v+(min k p+(min k q+clipped l k))))) ≤
      min k (x-3)+(min k y+(min k (z-1)+(min k (v-1)+(min k (p-1)+(min k (q-1)+clipped l k)))))
    rw [min_eq_left (show k ≤ x by omega),min_eq_left (show k ≤ x-3 by omega),
      min_eq_left (show k ≤ z by omega),min_eq_left (show k ≤ z-1 by omega),
      min_eq_left (show k ≤ v by omega),min_eq_left (show k ≤ v-1 by omega),
      min_eq_left (show k ≤ p by omega),min_eq_left (show k ≤ p-1 by omega),
      min_eq_left (show k ≤ q by omega),min_eq_left (show k ≤ q-1 by omega)]
  have F := noloss 1 (by decide) (by omega)
  have G := noloss 2 (by decide) (by omega)
  by_cases cap : y ≤ 8
  · exact sufficient19 M (by omega) (by omega) (fun i hi => (load i hi).trans cap)
  change y ≤ z+3 at zlim
  change z ≤ v+1 at vlim
  have limit : y ≤ 9 := by
    have H := clip_le (p::q::l) 3
    simp only [List.sum_cons] at H
    change _ = min 3 x+(min 3 y+(min 3 z+(min 3 v+clipped (p::q::l) 3))) at R
    omega
  refine sufficient23 M (by omega) (by omega) ?_ (fun i hi => (load i hi).trans limit)
  change _ = min 3 x+(min 3 y+(min 3 z+(min 3 v+(min 3 p+(min 3 q+clipped l 3))))) at R
  change 23 ≤ min 3 (x-3)+(min 3 y+(min 3 (z-1)+(min 3 (v-1)+(min 3 (p-1)+(min 3 (q-1)+clipped l 3)))))
  have loss (n : ℕ) : min 3 n ≤ min 3 (n-1)+1 := by omega
  have := loss p
  have := loss q
  omega

#print axioms middle
end
end KiwiLean.S0047.FiniteCore.Eight.Four
