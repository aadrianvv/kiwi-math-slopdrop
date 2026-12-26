import KiwiLean.S0047.FiniteNineCarve
/-! A direct column allocation for a band of area twenty-five. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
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

theorem tall_carve {a b : ℕ} {l : List ℕ} (size : a+b+l.sum = 53)
    (A : 15 ≤ a) (B : 2 ≤ b) (tall : a ≤ 20 ∨ b ≤ 12)
    (order : ∀ i ∈ l, i ≤ min b 12) (space4 : 20 ≤ min 4 a + (min 4 b + space 4 l)) :
    Carve (columnShape (a::b::l)) 4 := by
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
  have P : a-12 ≤ 8 ∨ b-j ≤ 8 := by dsimp [j];omega
  refine ⟨4,(a-12,12)::(b-j,j)::L,j::L.map Prod.snd,by decide,by decide,?_,
    two_reg (by omega) (by dsimp [j];omega) _,two_thin P t,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 12 ≤ a),
      Nat.sub_add_cancel (by dsimp [j];omega : j ≤ b)]
  · rw [List.sum_cons,mass]
    dsimp [j]
    omega
  simpa only [List.forall_mem_cons] using And.intro (min_le_left 4 (b-2)) limit

theorem quad_space {l : List ℕ} (limit : ∀ i ∈ l, i ≤ 6) :
    2*l.sum ≤ 3*space 4 l := by
  induction l with
  | nil => decide
  | cons i l ih =>
    have := limit i List.mem_cons_self
    have := ih (fun j hj => limit j (List.mem_cons_of_mem _ hj))
    rw [List.sum_cons,show space 4 (i::l) = min 4 i + space 4 l from rfl]
    omega

theorem short_carve {a b c : ℕ} {l : List ℕ} (A : 12 ≤ a) (a8 : a ≤ 14)
    (B : 3 ≤ b) (_b8 : b ≤ 14) (C : 2 ≤ c) (c8 : c ≤ 12)
    (size : a+b+c+l.sum = 53) (order : c ≤ b) (limit : ∀ i ∈ l, i ≤ c)
    (space4 : 20 ≤ min 4 a + (min 4 b + (min 4 c + space 4 l))) :
    Carve (columnShape (a::b::c::l)) 4 := by
  have thick : c ≤ 6 → 2*l.sum ≤ 3*space 4 l := fun h => quad_space (fun i hi => (limit i hi).trans h)
  let j := 13-(min 4 (c-2)+space 4 l)
  let k := max (c-8) (13-j-space 4 l)
  have H : ∀ i ∈ l, i ≤ 12 := fun i hi => (limit i hi).trans (by omega)
  have cap := debt_space (d:=4) H
  have cut : c-8+debt l ≤ 13 := by
    by_cases small : c ≤ 8
    · rw [debt_zero (fun i hi=>by have := limit i hi;omega)]
      omega
    have := debt_le (l:=c::l) (by simp only [List.forall_mem_cons]; exact ⟨by omega,H⟩)
    rw [show debt (c::l) = c-8+debt l from rfl, List.sum_cons] at this
    omega
  have room : j ≤ min 4 (b-3) := by dsimp [j];omega
  have room2 : k ≤ min 4 (c-2) := by dsimp [k,j];omega
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=4) (l:=l) H (k:=13-j-k)
    (by dsimp [k,j];omega) (by dsimp [k,j];omega)
  have R : Cut.RegularCyclicShape 7
      (columnShape ((a-12)::(b-j)::(c-k)::L.map Prod.fst)) := by
    have H := two_reg (by dsimp [j];omega : 3 ≤ b-j) (by dsimp [k];omega : 2 ≤ c-k)
      ((a-12)::L.map Prod.fst)
    have E : ((a-12)::(b-j)::(c-k)::L.map Prod.fst).Perm
        ((b-j)::(c-k)::(a-12)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,c-k]) (l₂:=L.map Prod.fst) (a:=a-12) |>.symm
    rwa [perm_shape E]
  refine ⟨4,(a-12,12)::(b-j,j)::(c-k,k)::L,j::k::L.map Prod.snd,by decide,by decide,?_,
    R,two_thin (l:=(c-k)::L.map Prod.fst) (Or.inl (by omega)) (by simp only [List.forall_mem_cons];exact ⟨by dsimp [k];omega,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 12 ≤ a),
      Nat.sub_add_cancel (by omega : j ≤ b),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ c)]
  · rw [List.sum_cons,List.sum_cons,mass]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨room.trans (min_le_left ..),room2.trans (min_le_left ..),cap⟩

#print axioms tall_carve
#print axioms short_carve
end
end KiwiLean.S0047.FiniteCore.Nine.Four
