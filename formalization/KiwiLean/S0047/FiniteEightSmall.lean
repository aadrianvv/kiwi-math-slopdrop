import KiwiLean.S0047.FiniteEightTwins
import KiwiLean.S0047.FiniteEightThreeCarve

/-! Paired cuts using the six-row guard. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1800000

theorem short_twins {a b c e d : ℕ} {l : List ℕ}
    (mode : d = 2 ∨ d = 3 ∧ 5 ≤ c ∧ 4 ≤ e)
    (A : 7 ≤ a) (a8 : a ≤ 8) (B : d+2 ≤ b) (b8 : b ≤ 8)
    (C : 3 ≤ c) (c8 : c ≤ 8) (E : 2 ≤ e) (e8 : e ≤ 8)
    (size : a+b+c+e+l.sum = 42) (limit : ∀ i ∈ l, i ≤ 8)
    (room : 15 ≤ d+d+min 2 (c-3)+min 2 (e-2)+space d l) :
    TwinCarve (columnShape (a::b::c::e::l)) 3 := by
  let j := min 2 (c-3)
  let k := min 2 (e-2)
  let x := a-(d+4)
  let y := b-(d+2)
  have cut := Six.debt_eight limit
  have room' : 15 ≤ d+d+j+k+Six.space d l := room
  obtain ⟨L,eq,mass,cap,h⟩ := Six.pack (d:=d) (l:=l)
    (fun i hi=>by have := limit i hi; omega) (k:=15-d-d-j-k)
    (by dsimp [j,k];omega) (by omega)
  have R : Cut.RegularCyclicShape 6
      (columnShape (x::y::(c-j)::(e-k)::L.map Prod.fst)) := by
    have H := reserve_pair (by dsimp [j];omega : 3 ≤ c-j) (by dsimp [k];omega : 2 ≤ e-k)
      (x::y::L.map Prod.fst)
    have P : (x::y::(c-j)::(e-k)::L.map Prod.fst).Perm
        ((c-j)::(e-k)::x::y::L.map Prod.fst) :=
      (List.perm_append_comm (l₁:=[x,y]) (l₂:=[c-j,e-k])).append_right _
    rwa [perm_shape P]
  refine ⟨d,(x,d+4)::(y,d+2)::(c-j,j)::(e-k,k)::L,j::k::L.map Prod.snd,by omega,by omega,?_,
    R,six_inn ?_,rfl,?_,?_,?_⟩
  · simp only [out,List.map_cons,eq,x,y,Nat.sub_add_cancel (by omega : d+4 ≤ a),Nat.sub_add_cancel B,
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ c),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ e)]
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by dsimp [x];omega,by dsimp [y];omega,by dsimp [j];omega,by dsimp [k];omega,h⟩
  · rw [List.sum_cons,List.sum_cons,mass]
    dsimp [j,k]
    omega
  · simp only [List.forall_mem_cons]
    exact ⟨by dsimp [j];omega,by dsimp [k];omega,cap⟩
  rcases mode with rfl|M
  · exact Or.inl le_rfl
  right
  exact ⟨L.map Prod.snd,by rw [show j=2 by dsimp [j];omega,show k=2 by dsimp [k];omega]⟩

theorem short_nine {b c : ℕ} {l : List ℕ} (B : 3 ≤ b) (b9 : b ≤ 9)
    (C : 2 ≤ c) (order : c ≤ b) (limit : ∀ i ∈ l, i ≤ c)
    (size : 9+b+c+l.sum = 42) (room : 12 ≤ min 3 (b-3)+min 3 (c-2)+space 3 l) :
    SixCarve (columnShape (9::b::c::l)) 3 := by
  let j := min 3 (b-3)
  let k := min 3 (c-2)
  have cut : Six.debt l ≤ 6 := by
    by_cases small : c ≤ 6
    · rw [Six.debt_zero (fun i hi=>(limit i hi).trans small)]
      decide
    have := Six.debt_le (l:=l) (fun i hi=>(limit i hi).trans (order.trans b9))
    omega
  have room' : 12 ≤ j+k+Six.space 3 l := room
  obtain ⟨L,eq,mass,cap,h⟩ := Six.pack (d:=3) (l:=l)
    (fun i hi=>(limit i hi).trans (order.trans b9)) (k:=12-j-k)
    (by dsimp [j,k];omega) (by omega)
  have R : Cut.RegularCyclicShape 6
      (columnShape (0::(b-j)::(c-k)::L.map Prod.fst)) := by
    have H := reserve_pair (by dsimp [j];omega : 3 ≤ b-j) (by dsimp [k];omega : 2 ≤ c-k)
      (0::L.map Prod.fst)
    have E : (0::(b-j)::(c-k)::L.map Prod.fst).Perm
        ((b-j)::(c-k)::0::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,c-k]) (l₂:=L.map Prod.fst) (a:=0) |>.symm
    rwa [perm_shape E]
  refine ⟨3,(0,9)::(b-j,j)::(c-k,k)::L,j::k::L.map Prod.snd,by decide,by decide,?_,
    R,six_inn ?_,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by dsimp [j];omega : j ≤ b),
      Nat.sub_add_cancel (by dsimp [k];omega : k ≤ c)]
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by decide,by dsimp [j];omega,by dsimp [k];omega,h⟩
  · rw [List.sum_cons,List.sum_cons,mass]
    dsimp [j,k]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨min_le_left ..,min_le_left ..,cap⟩

#print axioms short_twins
#print axioms short_nine
end
end KiwiLean.S0047.FiniteCore.Eight
