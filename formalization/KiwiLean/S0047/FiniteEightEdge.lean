import KiwiLean.S0047.FiniteEightTwins
import KiwiLean.S0047.FiniteEightThreeCarve

/-! When only two columns reach the third row, most of the band
can be filled by ordinary singletons. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

private theorem capacity {l : List ℕ} (limit : ∀ i ∈ l, i ≤ 2) :
    l.sum ≤ 2*Six.space 1 l ∧ l.sum = Six.space 2 l := by
  induction l with
  | nil => exact ⟨le_rfl,rfl⟩
  | cons a l ih =>
    have := limit a (by simp)
    have := ih (fun i hi=>limit i (by simp [hi]))
    change a+l.sum ≤ 2*(min 1 a+Six.space 1 l) ∧ a+l.sum = min 2 a+Six.space 2 l
    omega

theorem short_edge {a b : ℕ} {l : List ℕ} (A : 7 ≤ a) (a8 : a ≤ 8)
    (B : 3 ≤ b) (order : b ≤ a) (limit : ∀ i ∈ l, i ≤ 2) (mass : a+b+2+l.sum = 42) :
    SixCarve (columnShape (a::b::2::l)) 3 ∨ TwinCarve (columnShape (a::b::2::l)) 3 := by
  obtain ⟨room,room2⟩ := capacity limit
  have clear := Six.debt_zero (l:=l) (fun i hi=>(limit i hi).trans (by decide))
  by_cases full : b = 8
  · have eq : a = 8 := by omega
    subst a b
    obtain ⟨L,eq,m,cap,h⟩ := Six.pack (d:=2) (l:=l)
      (fun i hi=>(limit i hi).trans (by decide)) (k:=11) (by omega) (by omega)
    have reg : Cut.RegularCyclicShape 6
        (columnShape (2::4::2::L.map Prod.fst)) := by
      rw [perm_shape (List.Perm.swap 4 2 (2::L.map Prod.fst))]
      exact reserve_pair (by decide) (by decide) _
    right
    refine ⟨2,(2,6)::(4,4)::(2,0)::L,0::L.map Prod.snd,by decide,by decide,?_,
      reg,six_inn ?_,rfl,?_,?_,Or.inl le_rfl⟩
    · simp only [out,List.map_cons,eq]
    · simp only [List.map_cons,List.forall_mem_cons]
      exact ⟨by decide,by decide,by decide,h⟩
    · rw [List.sum_cons,m]
    simp only [List.forall_mem_cons]
    exact ⟨Nat.zero_le _,cap⟩
  left
  let j := min 1 (b-3)
  obtain ⟨L,eq,m,cap,h⟩ := Six.pack (d:=1) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=14-j) (by omega) (by dsimp [j];omega)
  have R : Cut.RegularCyclicShape 6
      (columnShape ((a-7)::(b-j)::2::L.map Prod.fst)) := by
    have H := reserve_pair (by dsimp [j];omega : 3 ≤ b-j) (show 2 ≤ 2 by decide) ((a-7)::L.map Prod.fst)
    have E : ((a-7)::(b-j)::2::L.map Prod.fst).Perm
        ((b-j)::2::(a-7)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,2]) (l₂:=L.map Prod.fst) (a:=a-7) |>.symm
    rwa [perm_shape E]
  refine ⟨1,(a-7,7)::(b-j,j)::(2,0)::L,j::0::L.map Prod.snd,by decide,by decide,?_,
    R,six_inn ?_,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel A,
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ b)]
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by omega,by dsimp [j];omega,by decide,h⟩
  · rw [List.sum_cons,List.sum_cons,m]
    dsimp [j]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨min_le_left ..,Nat.zero_le _,cap⟩

#print axioms short_edge
end
end KiwiLean.S0047.FiniteCore.Eight
