import KiwiLean.S0047.FiniteFourNineTail
import KiwiLean.S0047.FiniteFourNineTwins

/-! Two ordinary trims with equal base height. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

theorem twin_trim {u f g a b c d : ℕ} {l : List ℕ}
    (U : 0 < u) (uu : u ≤ 3) (fg : f+g=4)
    (A : u+2*f ≤ a) (a8 : a ≤ u+2*f+8)
    (B : u+2*g ≤ b) (b8 : b ≤ u+2*g+8)
    (C : 4 ≤ c) (D : 4 ≤ d)
    (limit : ∀ i ∈ c::d::l, i ≤ 8+u)
    (cut : debt (c::d::l) ≤ 17-2*u)
    (room : 17-2*u ≤ min u (c-3) + min u (d-2) + space u l) :
    TwinCarve (columnShape (a::b::c::d::l)) := by
  obtain ⟨L,eq,mass,cap,h,R⟩ := tail_pack (d:=u) (l:=l) (by omega : 3 ≤ c)
    (by omega : 2 ≤ d) limit cut room
  refine ⟨u,f,g,(a-(u+2*f),u+2*f)::(b-(u+2*g),u+2*g)::L,L.map Prod.snd,
    by omega,U,fg,?_,R [a-(u+2*f),b-(u+2*g)],?_,rfl,?_,cap,Or.inl uu⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel A,Nat.sub_add_cancel B]
  · apply clear_tail
    simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,h⟩
  omega

theorem small_two {f g a b c d : ℕ} {l : List ℕ}
    (fg : f+g=4) (A : 2+2*f ≤ a) (a8 : a ≤ 2+2*f+8)
    (B : 2+2*g ≤ b) (b8 : b ≤ 2+2*g+8)
    (ab : a+b ≤ 22) (narrow : a+b ≤ 14 ∨ c ≤ 4)
    (C : 4 ≤ c) (c6 : c ≤ 6) (D : 4 ≤ d) (dc : d ≤ c)
    (size : a+b+c+d+l.sum = 53) (limit : ∀ i ∈ l, i ≤ d) :
    TwinCarve (columnShape (a::b::c::d::l)) := by
  refine twin_trim (u:=2) (by decide) (by decide) fg A a8 B b8 C D ?_ ?_ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩
  · rw [debt_zero (by simp only [List.forall_mem_cons];exact
      ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩)]
    omega
  by_cases low : c ≤ 4
  · have := space_bound (l:=l) (by decide : 2 ≤ 4) (fun i hi => by have := limit i hi;omega)
    omega
  have := space_bound (l:=l) (by decide : 2 ≤ 6) (fun i hi => by have := limit i hi;omega)
  omega

theorem small_three {f g a b c d : ℕ} {l : List ℕ}
    (fg : f+g=4) (A : 3+2*f ≤ a) (a8 : a ≤ 3+2*f+8)
    (B : 3+2*g ≤ b) (b8 : b ≤ 3+2*g+8)
    (ab : a+b ≤ 22) (_narrow : a+b ≤ 18 ∨ c ≤ 6)
    (C : 4 ≤ c) (c9 : c ≤ 9) (D : 4 ≤ d) (dc : d ≤ c)
    (size : a+b+c+d+l.sum = 53) (limit : ∀ i ∈ l, i ≤ d) :
    TwinCarve (columnShape (a::b::c::d::l)) := by
  have h : ∀ i ∈ c::d::l, i ≤ 9 := by
    simp only [List.forall_mem_cons]
    exact ⟨by omega,by omega,fun i hi=>by have := limit i hi;omega⟩
  refine twin_trim (u:=3) (by decide) (by decide) fg A a8 B b8 C D
    (fun i hi=>(h i hi).trans (by decide)) ?_ ?_
  · have e : 9*debt (c::d::l) ≤ (c::d::l).sum := by
      generalize c::d::l = s at h ⊢
      clear limit size
      induction s with
      | nil => decide
      | cons i l ih =>
        have := h i List.mem_cons_self
        have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
        rw [show debt (i::l) = i-8+debt l from rfl,List.sum_cons]
        omega
    rw [List.sum_cons,List.sum_cons] at e
    omega
  by_cases low : d ≤ 6
  · have := space_bound (l:=l) (by decide : 3 ≤ 6) (fun i hi => by have := limit i hi;omega)
    omega
  have := space_bound (l:=l) (by decide : 3 ≤ 9) (fun i hi => by have := limit i hi;omega)
  omega

#print axioms small_two
#print axioms small_three
end
end KiwiLean.S0047.FiniteCore.Nine.Four
