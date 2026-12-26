import KiwiLean.S0047.FiniteFourNineWide
import KiwiLean.S0047.FiniteFourNineTriple

/-! The three marked columns are needed only at height seven
when the second column has height four or five. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

theorem small_edge {a b c d e : ℕ} {l : List ℕ}
    (A : a = 7) (B : b ≤ 5) (D : 4 ≤ d) (E : 2 ≤ e)
    (cb : c ≤ b) (dc : d ≤ c) (ed : e ≤ d)
    (size : a+b+c+d+e+l.sum = 53) (limit : ∀ i ∈ l, i ≤ e) :
    TripleCarve (columnShape (a::b::c::d::e::l)) := by
  have H : ∀ i ∈ d::e::l, i ≤ 5 := by
    simp only [List.forall_mem_cons]
    exact ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩
  have cut : debt (d::e::l) ≤ 11 := by
    rw [debt_zero (fun i hi => (H i hi).trans (by decide))]
    decide
  have room : 11 ≤ min 2 (d-3) + min 2 (e-2) + space 2 l := by
    have := space_bound (l:=l) (by decide : 2 ≤ 5) (fun i hi => by have := limit i hi;omega)
    omega
  obtain ⟨L,eq,mass,cap,h,R⟩ := tail_pack (d:=2) (l:=l) (by omega : 3 ≤ d) E
    (fun i hi => (H i hi).trans (by decide)) cut room
  refine ⟨(a-6,6)::(b-4,4)::(c-4,4)::L,L.map Prod.snd,
    ?_,R [a-6,b-4,c-4],?_,rfl,mass,cap⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 6 ≤ a),
      Nat.sub_add_cancel (by omega : 4 ≤ b),Nat.sub_add_cancel (by omega : 4 ≤ c)]
  · apply clear_tail
    simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,by omega,h⟩

theorem small_choice {a b c d e : ℕ} {l : List ℕ}
    (A : 7 ≤ a) (a11 : a ≤ 11) (D : 4 ≤ d) (E : 2 ≤ e)
    (ba : b ≤ a) (cb : c ≤ b) (dc : d ≤ c) (ed : e ≤ d)
    (size : a+b+c+d+e+l.sum = 53) (limit : ∀ i ∈ l, i ≤ e) :
    TwinCarve (columnShape (a::b::c::d::e::l)) ∨
    TripleCarve (columnShape (a::b::c::d::e::l)) := by
  have H : ∀ i ∈ e::l, i ≤ d := by
    simp only [List.forall_mem_cons]
    exact ⟨ed,fun i hi=>(limit i hi).trans ed⟩
  have S : a+b+c+d+(e::l).sum = 53 := by rw [List.sum_cons];omega
  by_cases edge : a = 7 ∧ b ≤ 5
  · exact Or.inr (small_edge edge.1 edge.2 D E cb dc ed size limit)
  left
  by_cases high : 10 ≤ a ∧ 7 ≤ c
  · exact small_four high.1 a11 high.2 D E ba cb dc ed size limit
  by_cases first : 9 ≤ a ∧ 5 ≤ b
  · exact small_three (f:=3) (g:=1) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) D dc S H
  by_cases eq3 : 7 ≤ b
  · exact small_three (f:=2) (g:=2) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) D dc S H
  by_cases eq2 : a = 7
  · exact small_two (f:=2) (g:=2) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) D dc S H
  exact small_two (f:=3) (g:=1) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) D dc S H

#print axioms small_choice
end
end KiwiLean.S0047.FiniteCore.Nine.Four
