import KiwiLean.S0047.FiniteNineTall
import KiwiLean.S0047.FiniteTwistTable52

/-! A tall second or third column forces all the rank inequalities
for the finite allocation at 53. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset Shape
set_option maxHeartbeats 2000000

open Nine

theorem sufficient11 {l : List ℕ} (size : l.sum = 46) (one : 12 ≤ clipped l 1)
    (two : 30 ≤ clipped l 2) (bound : ∀ i ∈ l, i ≤ 11)
    (t : ℕ) : exactCutBound table53.split.ds t ≤ clipped l t := by
  by_cases large : 11 ≤ t
  · rw [clip_eq (fun i hi => (bound i hi).trans large),size]
    have K : (sortHigh table53.split.ds).length = 11 := by decide +kernel
    by_cases small : t ≤ 11
    · have X : ∀ t ∈ List.range 12, exactCutBound table53.split.ds t ≤ 46 := by decide +kernel
      exact X t (List.mem_range.mpr (by omega))
    unfold exactCutBound exactCutThreshold
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table53.split.ds).length ≤ t-1)]
    change 0*t+(table53.split.ds.map (· - 0)).sum ≤ 46
    rw [Nat.zero_mul]
    decide +kernel
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  have H := chord (t:=t) (by omega) (by omega : t ≤ 11) bound
  have J := Nat.mul_le_mul_left (11-t) two
  have K : ∀ t ∈ List.range 11, 2 ≤ t →
      9*exactCutBound table53.split.ds t ≤ (11-t)*30+(t-2)*46+8 := by decide +kernel
  have E := K t (List.mem_range.mpr (by omega)) (by omega)
  rw [size] at H
  omega

theorem sufficient10 {l : List ℕ} (size : l.sum = 46) (one : 12 ≤ clipped l 1)
    (two : 26 ≤ clipped l 2) (bound : ∀ i ∈ l, i ≤ 10)
    (t : ℕ) : exactCutBound table53.split.ds t ≤ clipped l t := by
  by_cases large : 10 ≤ t
  · rw [clip_eq (fun i hi => (bound i hi).trans large),size]
    have K : (sortHigh table53.split.ds).length = 11 := by decide +kernel
    by_cases small : t ≤ 11
    · have X : ∀ t ∈ List.range 12, exactCutBound table53.split.ds t ≤ 46 := by decide +kernel
      exact X t (List.mem_range.mpr (by omega))
    unfold exactCutBound exactCutThreshold
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table53.split.ds).length ≤ t-1)]
    change 0*t+(table53.split.ds.map (· - 0)).sum ≤ 46
    rw [Nat.zero_mul]
    decide +kernel
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  have H := chord (t:=t) (by omega) (by omega : t ≤ 10) bound
  have J := Nat.mul_le_mul_left (10-t) two
  have K : ∀ t ∈ List.range 10, 2 ≤ t →
      8*exactCutBound table53.split.ds t ≤ (10-t)*26+(t-2)*46+7 := by decide +kernel
  have E := K t (List.mem_range.mpr (by omega)) (by omega)
  rw [size] at H
  omega

theorem clip_rank {x y z v p q : ℕ} (l : List ℕ) (X : 5 ≤ x)
    (H : ∀ t,exactCutBound table53.split.ds t ≤ clipped ((x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l) t) :
    Rank table53.split.ds 4 x y (z::v::p::q::l) := by
  intro t _
  have E := H t
  change _ ≤ min t (x-3)+(min t y+(min t (z-1)+(min t (v-1)+(min t (p-1)+(min t (q-1)+clipped l t))))) at E
  have tail : (∑j : Fin l.length,min t (l.get j)) = clipped l t := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map l (min t))
  change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
    ∑ j : Fin (l.length+4), min t ((z::v::p::q::l).get j-slimShort 4 j)
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have notlow (i : ℕ) : ¬ i+1+1+1+1 < 4 := by omega
  have two (i : ℕ) : 1 % (i + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  have t3 (i : ℕ) : 2 % (i + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [two,t3,notlow,slimA,slimB,show x ≠ 2 by omega,slimShort]
  unfold clipped at E tail
  omega

theorem tall {μ : YoungDiagram} (area : μ.card = 53)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (excess : 34 ≤ μ.colLen 0+μ.colLen 1 ∨ 13 ≤ μ.colLen 2) :
    Both (finiteSource 43) μ := by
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
  have width (k : ℕ) : clipped (x::y::z::v::p::q::l) k+x+y ≤ 53+2*k := by
    change min k x+(min k y+clipped (z::v::p::q::l) k)+x+y ≤ _
    have L := clip_le (z::v::p::q::l) k
    simp only [List.sum_cons] at L
    omega
  have loss (k : ℕ) (h : k ≤ 2) : clipped (x::y::z::v::p::q::l) k ≤
      clipped ((x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l) k+4 := by
    change min k x+(min k y+(min k z+(min k v+(min k p+(min k q+clipped l k))))) ≤ min k (x-3)+(min k y+(min k (z-1)+(min k (v-1)+(min k (p-1)+(min k (q-1)+clipped l k)))))+4
    have bound1 (n : ℕ) : min k n ≤ min k (n-1)+1 := by omega
    rw [min_eq_left (show k ≤ x by omega),min_eq_left (show k ≤ x-3 by omega)]
    have := bound1 z
    have := bound1 v
    have := bound1 p
    have := bound1 q
    omega
  apply Frame.transfer valid53.2.1 area height rows (by omega)
  · change 2 < slimA x
    rw [slimA,ite_eq_right (by omega : x ≠ 2)]
    decide
  left
  apply clip_rank l wide
  have M : ((x-3)::y::(z-1)::(v-1)::(p-1)::(q-1)::l).sum = 46 := by
    have V : 0 < v := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 3 < μ.colLen 0))
    simp only [List.sum_cons];omega
  have E := loss 2 (by decide)
  have F := loss 1 (by decide)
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
  rcases excess with L|L
  · have := width 2
    refine sufficient11 M ?_ (by omega) (fun i hi => (load i hi).trans (by omega))
    by_cases D : 5 < μ.colLen 1
    · have := noloss 1 (by decide) D
      omega
    omega
  have := width 3
  have := noloss 1 (by decide) (by omega)
  have := noloss 2 (by decide) (by omega)
  exact sufficient10 M (by omega) (by omega) (fun i hi => (load i hi).trans (by omega))

#print axioms tall
end
end KiwiLean.S0047.FiniteCore.Nine.Four
