import KiwiLean.S0047.FiniteNinePack

/-! A direct column allocation for a band of area nineteen. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

def Carve (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (L : List (ℕ×ℕ)) (v : List ℕ), d ≤ 4 ∧ 0 < d ∧ out L = μ ∧
    Cut.RegularCyclicShape 7 (inn L) ∧ (inn L).rowLen 8 ≤ 1 ∧
    wt L = columnShape ((d+2*r)::v) ∧ d+v.sum = 17 ∧ ∀ i ∈ v, i ≤ d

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

theorem tall_carve {a b : ℕ} {l : List ℕ} (size : a+b+l.sum = 47)
    (A : 9 ≤ a) (B : 2 ≤ b) (tall : a ≤ 14 ∨ b ≤ 12)
    (order : ∀ i ∈ l, i ≤ min b 12) (space4 : 22 ≤ min 4 a + (min 4 b + space 4 l)) :
    Carve (columnShape (a::b::l)) 1 := by
  let j := min 4 (b-2)
  have cut : debt l ≤ 13-j := by
    by_cases small : b ≤ 8
    · rw [debt_zero (fun i hi=>by have := order i hi;omega)]
      exact Nat.zero_le _
    have := debt_le (l:=l) (fun i hi=>by have := order i hi;omega)
    dsimp [j]
    omega
  obtain ⟨L,eq,mass,limit,t⟩ := pack (d:=4) (l:=l)
    (fun i hi=>by have := order i hi;omega) cut (by dsimp [j];omega)
  have P : a-6 ≤ 8 ∨ b-j ≤ 8 := by dsimp [j];omega
  refine ⟨4,(a-6,6)::(b-j,j)::L,j::L.map Prod.snd,by decide,by decide,?_,
    two_reg (by omega) (by dsimp [j];omega) _,two_thin P t,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 6 ≤ a),
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ b)]
  · rw [List.sum_cons,mass]
    dsimp [j]
    omega
  simpa only [List.forall_mem_cons] using And.intro (min_le_left 4 (b-2)) limit

theorem wide_carve {a : ℕ} {l : List ℕ} (A : 7 ≤ a) (limit : ∀ i ∈ l, i ≤ 2)
    (room : 16 ≤ space 1 l) : Carve (columnShape (a::2::l)) 1 := by
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=1) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=16)
    (by rw [debt_zero (fun i hi=>(limit i hi).trans (by decide))];decide) room
  refine ⟨1,(a-3,3)::(2,0)::L,0::L.map Prod.snd,by decide,by decide,?_,
    two_reg (by omega) (by decide) _,two_thin (Or.inr (by decide)) h,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 3 ≤ a),Nat.add_zero]
  · rw [List.sum_cons,mass]
  simpa only [List.forall_mem_cons] using And.intro (Nat.zero_le 1) cap

theorem short_carve {a b c : ℕ} {l : List ℕ} (A : 7 ≤ a) (a8 : a ≤ 8)
    (B : 3 ≤ b) (b8 : b ≤ 8) (C : 2 ≤ c) (c8 : c ≤ 8)
    (limit : ∀ i ∈ l, i ≤ 8) (space4 : 22 ≤ min 4 a + (min 4 b + (min 4 c + space 4 l))) :
    Carve (columnShape (a::b::c::l)) 1 := by
  let j := min 4 (b-3)
  let k := min 4 (c-2)
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=4) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=13-j-k)
    (by rw [debt_zero limit];exact Nat.zero_le _) (by dsimp [j,k];omega)
  have R : Cut.RegularCyclicShape 7
      (columnShape ((a-6)::(b-j)::(c-k)::L.map Prod.fst)) := by
    have H := two_reg (by dsimp [j];omega : 3 ≤ b-j) (by dsimp [k];omega : 2 ≤ c-k)
      ((a-6)::L.map Prod.fst)
    have E : ((a-6)::(b-j)::(c-k)::L.map Prod.fst).Perm
        ((b-j)::(c-k)::(a-6)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,c-k]) (l₂:=L.map Prod.fst) (a:=a-6) |>.symm
    rwa [perm_shape E]
  refine ⟨4,(a-6,6)::(b-j,j)::(c-k,k)::L,j::k::L.map Prod.snd,by decide,by decide,?_,
    R,two_thin (l:=(c-k)::L.map Prod.fst) (Or.inl (by omega)) (by simp only [List.forall_mem_cons];exact ⟨by omega,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 6 ≤ a),
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ b),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ c)]
  · rw [List.sum_cons,List.sum_cons,mass]
    dsimp [j,k]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨min_le_left ..,min_le_left ..,cap⟩

#print axioms tall_carve
#print axioms short_carve
#print axioms wide_carve
end
end KiwiLean.S0047.FiniteCore.Nine
