import KiwiLean.S0047.FiniteSevenPredicate

/-! A linear certificate scan for a fixed pair of leading rows.
An entry either supplies the actual column cut or invokes the
rank inequality, evaluated directly on the remaining row lengths. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

theorem suffix_mem {μ : YoungDiagram} {n x y : ℕ} {l : List ℕ}
    (area : μ.card = n) (height : 7 ≤ μ.colLen 0) (rows : μ.rowLens = x::y::l) :
    l ∈ suffixes n x y := by
  have E := rowLens_in_partitionRows μ
  rw [area,rows,mem_partitionRows] at E
  obtain ⟨size,sort,pos⟩ := E
  have len := congrArg List.length rows
  simp only [length_rowLens,List.length_cons] at len
  simp only [List.sum_cons] at size
  simp only [List.sortedGE_iff_pairwise,List.pairwise_cons] at sort
  refine List.mem_filter.mpr ⟨?_,by exact decide_eq_true (by omega)⟩
  rw [quickPartitionRows_eq,mem_partitionRows]
  exact ⟨by omega,List.sortedGE_iff_pairwise.mpr sort.2.2,fun j hj=>
    ⟨(pos j (by simp [hj])).1,sort.2.1 j hj⟩⟩

theorem scan_sound {p : List ℕ → Hint → Bool} {ls : List (List ℕ)} {hs : List Hint}
    (ok : scan p ls hs = true) {l : List ℕ} (mem : l ∈ ls) :
    ∃ h, p l h = true := by
  induction ls generalizing hs with
  | nil => simp at mem
  | cons a ls ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [scan,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨h,ok.1⟩
      exact ih ok.2 mem

theorem rank1_sound {x y : ℕ} {l : List ℕ} (wide : 5 ≤ x) (ok : rank1 x y l = true) :
    Rank table30.split.ds 1 x y l := by
  cases l with
  | nil => contradiction
  | cons z zs =>
    intro t ht
    rw [rank1,List.all_eq_true] at ok
    have H := of_decide_eq_true (ok t ht)
    change _ ≤ min t (x-slimA x)+min t (y-slimB x)+
      ∑ j : Fin (zs.length+1), min t ((z::zs).get j-slimShort 1 j)
    rw [Fin.sum_univ_succ]
    simp [slimA,slimB,show x ≠ 2 by omega,slimShort]
    have tail : (∑j : Fin zs.length,min t (zs.get j)) = (zs.map (min t)).sum := by
      rw [←List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map zs (min t))
    omega

#print axioms rank1_sound
#print axioms suffix_mem
end
end KiwiLean.S0047.FiniteCore.Seven
