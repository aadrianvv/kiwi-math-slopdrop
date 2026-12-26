import KiwiLean.S0047.FiniteFourNineTrim

/-! A base of height four leaves one full column before the two
marked columns, so their eight positions stay away from both ends. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

theorem debt_ten {l : List ℕ} (limit : ∀ i ∈ l, i ≤ 10) :
    5*debt l ≤ l.sum := by
  induction l with
  | nil => decide
  | cons i l ih =>
    have := limit i List.mem_cons_self
    have := ih (fun j hj => limit j (List.mem_cons_of_mem _ hj))
    rw [show debt (i::l) = i-8+debt l from rfl,List.sum_cons]
    omega

theorem small_four {a b c d e : ℕ} {l : List ℕ}
    (A : 10 ≤ a) (a11 : a ≤ 11) (C : 7 ≤ c) (D : 4 ≤ d) (E : 2 ≤ e)
    (ba : b ≤ a) (cb : c ≤ b) (dc : d ≤ c) (ed : e ≤ d)
    (size : a+b+c+d+e+l.sum = 53) (limit : ∀ i ∈ l, i ≤ e) :
    TwinCarve (columnShape (a::b::c::d::e::l)) := by
  have H : ∀ i ∈ d::e::l, i ≤ 8+4 := by
    simp only [List.forall_mem_cons]
    exact ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩
  have cut : debt (d::e::l) ≤ 5 := by
    by_cases small : d ≤ 8
    · rw [debt_zero (by simp only [List.forall_mem_cons]; exact
        ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩)]
      decide
    by_cases big : d = 11
    · have h := debt_ten (l:=e::l) (by simp only [List.forall_mem_cons];exact
        ⟨by omega,fun i hi=>by have := limit i hi;omega⟩)
      rw [List.sum_cons] at h
      rw [show debt (d::e::l) = d-8+debt (e::l) from rfl]
      omega
    have h := debt_ten (l:=d::e::l) (by simp only [List.forall_mem_cons];exact
      ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩)
    rw [List.sum_cons,List.sum_cons] at h
    omega
  have room : 5 ≤ min 4 (d-3) + min 4 (e-2) + space 4 l := by
    by_cases small : d ≤ 6
    · have := space_bound (l:=l) (by decide : 4 ≤ 6) (fun i hi => by have := limit i hi;omega)
      omega
    by_cases low : e ≤ 2
    · have := space_bound (l:=l) (by decide : 4 ≤ 4) (fun i hi => by have := limit i hi;omega)
      omega
    omega
  obtain ⟨L,eq,mass,cap,h,R⟩ := tail_pack (d:=4) (l:=l) (by omega : 3 ≤ d) E H cut room
  refine ⟨4,3,1,(a-10,10)::(b-6,6)::(c-4,4)::L,4::L.map Prod.snd,
    by decide,by decide,rfl,?_,R [a-10,b-6,c-4],?_,rfl,?_,?_,Or.inr ⟨_,rfl⟩⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel A,Nat.sub_add_cancel (by omega : 6 ≤ b),
      Nat.sub_add_cancel (by omega : 4 ≤ c)]
  · apply clear_tail
    simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,by omega,h⟩
  · rw [List.sum_cons,mass]
  simp only [List.forall_mem_cons]
  exact ⟨le_rfl,cap⟩

#print axioms small_four
end
end KiwiLean.S0047.FiniteCore.Nine.Four
