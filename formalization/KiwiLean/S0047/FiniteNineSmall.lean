import KiwiLean.S0047.FiniteNineTwins

/-! Reserve the cells of a regular shape in the third and fourth
columns, then fill a pair of marked columns and the ordinary slots. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

private theorem two_reg {a b : ℕ} (a3 : 3 ≤ a) (b2 : 2 ≤ b) (l : List ℕ) :
    Cut.RegularCyclicShape 7 (columnShape (a::b::l)) := by
  have E : 2 ≤ (columnShape (a::b::l)).rowLen 1 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have F : 0 < (columnShape (a::b::l)).rowLen 2 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have := (columnShape (a::b::l)).rowLen_anti 0 1 (by decide)
  exact ⟨mem_iff_lt_rowLen.mpr F,mem_iff_lt_rowLen.mpr (by omega),Or.inl (mem_iff_lt_rowLen.mpr E)⟩

private theorem two_thin {a b : ℕ} {l : List ℕ} (h : a ≤ 8 ∨ b ≤ 8) (limit : ∀ i ∈ l, i ≤ 8) :
    (columnShape (a::b::l)).rowLen 8 ≤ 1 := by
  have E : l.countP (fun n => decide (8 < n)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    simp [limit i hi]
  simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq,E]
  split_ifs <;>omega

theorem debt_nine {l : List ℕ} (H : ∀ i ∈ l, i ≤ 9) : 9*debt l ≤ l.sum := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have := H x (by simp)
    have := ih (fun i hi=>H i (by simp [hi]))
    rw [show debt (x::l) = x-8+debt l from rfl,List.sum_cons]
    omega


theorem short_edge {a b : ℕ} {l : List ℕ} (A : 7 ≤ a) (a9 : a ≤ 9)
    (B : 3 ≤ b) (limit : ∀ i ∈ l, i ≤ 2) (room : 16 ≤ space 1 l) :
    Carve (columnShape (a::b::2::l)) 3 := by
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=1) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=16)
    (by rw [debt_zero (fun i hi=>(limit i hi).trans (by decide))];decide) room
  have R : Cut.RegularCyclicShape 7
      (columnShape ((a-7)::b::2::L.map Prod.fst)) := by
    have H := two_reg B (show 2 ≤ 2 by decide) ((a-7)::L.map Prod.fst)
    have E : ((a-7)::b::2::L.map Prod.fst).Perm
        (b::2::(a-7)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b,2]) (l₂:=L.map Prod.fst) (a:=a-7) |>.symm
    rwa [perm_shape E]
  refine ⟨1,(a-7,7)::(b,0)::(2,0)::L,0::0::L.map Prod.snd,by decide,by decide,?_,
    R,two_thin (l:=2::L.map Prod.fst) (Or.inl (by omega))
      (by simp only [List.forall_mem_cons];exact ⟨by decide,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel A,Nat.add_zero]
  · rw [List.sum_cons,List.sum_cons,mass]
  simp only [List.forall_mem_cons]
  exact ⟨Nat.zero_le _,Nat.zero_le _,cap⟩

theorem short_twins {a b c e d r : ℕ} {l : List ℕ} (D : 1 ≤ d) (D3 : d ≤ 3)
    (A : d+2*(r-1) ≤ a) (a9 : a ≤ 9) (B : d+2 ≤ b)
    (C : 3 ≤ c) (c9 : c ≤ 9) (E : 2 ≤ e) (e9 : e ≤ 9)
    (size : l.sum ≤ 53) (limit : ∀ i ∈ l, i ≤ 9)
    (room : 17 ≤ d+d+min d (c-3)+min d (e-2)+space d l) :
    TwinCarve (columnShape (a::b::c::e::l)) r := by
  let j := min d (c-3)
  let k := min d (e-2)
  let x := a-(d+2*(r-1))
  let y := b-(d+2)
  have cut := debt_nine limit
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=d) (l:=l)
    (fun i hi=>by have := limit i hi; omega) (k:=17-d-d-j-k)
    (by dsimp [j,k];omega) (by dsimp [j,k];omega)
  have R : Cut.RegularCyclicShape 7
      (columnShape (x::y::(c-j)::(e-k)::L.map Prod.fst)) := by
    have H := two_reg (by dsimp [j];omega : 3 ≤ c-j) (by dsimp [k];omega : 2 ≤ e-k)
      (x::y::L.map Prod.fst)
    have P : (x::y::(c-j)::(e-k)::L.map Prod.fst).Perm
        ((c-j)::(e-k)::x::y::L.map Prod.fst) :=
      (List.perm_append_comm (l₁:=[x,y]) (l₂:=[c-j,e-k])).append_right _
    rwa [perm_shape P]
  refine ⟨d,(x,d+2*(r-1))::(y,d+2)::(c-j,j)::(e-k,k)::L,j::k::L.map Prod.snd,D3,D,?_,
    R,two_thin (l:=(c-j)::(e-k)::L.map Prod.fst) (Or.inl (by dsimp [x];omega))
      (by simp only [List.forall_mem_cons];exact ⟨by dsimp [j];omega,by dsimp [k];omega,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,x,y,Nat.sub_add_cancel A,Nat.sub_add_cancel B,
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ c),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ e)]
  · rw [List.sum_cons,List.sum_cons,mass]
    dsimp [j,k]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨min_le_left ..,min_le_left ..,cap⟩

#print axioms short_edge
#print axioms short_twins
end
end KiwiLean.S0047.FiniteCore.Nine
