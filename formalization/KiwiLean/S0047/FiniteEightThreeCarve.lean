import KiwiLean.S0047.FiniteEightClear
import KiwiLean.S0047.FiniteNineChord
import KiwiLean.S0047.FiniteEightSixPack

/-! A direct column allocation for a band of area twenty-one. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

theorem reserve_pair {a b : ℕ} (a3 : 3 ≤ a) (b2 : 2 ≤ b) (l : List ℕ) :
    Cut.RegularCyclicShape 6 (columnShape (a::b::l)) := by
  have E : 2 ≤ (columnShape (a::b::l)).rowLen 1 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have F : 0 < (columnShape (a::b::l)).rowLen 2 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have := (columnShape (a::b::l)).rowLen_anti 0 1 (by decide)
  exact ⟨mem_iff_lt_rowLen.mpr F,mem_iff_lt_rowLen.mpr (by omega),Or.inl (mem_iff_lt_rowLen.mpr E)⟩

private theorem keep_thin {a b : ℕ} {l : List ℕ} (h : a ≤ 5 ∨ b ≤ 5) (limit : ∀ i ∈ l, i ≤ 5) :
    (columnShape (a::b::l)).rowLen 5 ≤ 1 := by
  have E : l.countP (fun n => decide (5 < n)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    simp [limit i hi]
  simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq,E]
  split_ifs <;>omega

theorem tall_three_carve {a b : ℕ} {l : List ℕ} (size : a+b+l.sum = 42)
    (A : 13 ≤ a) (B : 2 ≤ b) (tall : a ≤ 15 ∨ b ≤ 9)
    (order : ∀ i ∈ l, i ≤ min b 9) (space4 : 20 ≤ min 4 a + (min 4 b + space 4 l)) :
    Carve (columnShape (a::b::l)) 3 := by
  have H : ∀ i ∈ l, i ≤ 9 := fun i hi => by have := order i hi; omega
  have cap := debt_space (d:=4) H
  let j := max (if a ≤ 15 then 0 else b-5) (11-space 4 l)
  have cut : debt l + j ≤ 11 := by
    have low : 9*debt l ≤ 4*l.sum := debt_le H
    by_cases small : b ≤ 5
    · rw [debt_zero (fun i hi=>by have := order i hi;omega)]
      dsimp [j]
      split <;>omega
    by_cases small' : a ≤ 15
    · dsimp [j]
      rw [ite_eq_left small']
      omega
    have := debt_le (l:=b::l) (by simp only [List.forall_mem_cons]; exact ⟨by omega,H⟩)
    rw [show debt (b::l) = b-5+debt l from rfl, List.sum_cons] at this
    dsimp [j]
    rw [ite_eq_right small']
    omega
  have room : j ≤ min 4 (b-2) := by
    dsimp [j]
    split <;> omega
  obtain ⟨L,eq,mass,limit,t⟩ := pack (d:=4) (l:=l) H (k:=11-j)
    (by omega) (by dsimp [j];omega)
  have P : a-10 ≤ 5 ∨ b-j ≤ 5 := by dsimp [j];split <;>omega
  refine ⟨4,(a-10,10)::(b-j,j)::L,j::L.map Prod.snd,by decide,by decide,?_,
    reserve_pair (by omega) (by omega) _,keep_thin P t,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 10 ≤ a),
      Nat.sub_add_cancel (by omega : j ≤ b)]
  · rw [List.sum_cons,mass]
    omega
  simpa only [List.forall_mem_cons] using And.intro (room.trans (min_le_left ..)) limit

theorem wide_three_carve {a : ℕ} {l : List ℕ} (A : 10 ≤ a) (limit : ∀ i ∈ l, i ≤ 2)
    (room : 14 ≤ space 1 l) : Carve (columnShape (a::2::l)) 3 := by
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=1) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=14)
    (by rw [debt_zero (fun i hi=>(limit i hi).trans (by decide))];decide) room
  refine ⟨1,(a-7,7)::(2,0)::L,0::L.map Prod.snd,by decide,by decide,?_,
    reserve_pair (by omega) (by decide) _,keep_thin (Or.inr (by decide)) h,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 7 ≤ a),Nat.add_zero]
  · rw [List.sum_cons,mass]
  simpa only [List.forall_mem_cons] using And.intro (Nat.zero_le 1) cap

theorem short_three_carve {a b c : ℕ} {l : List ℕ} (A : 10 ≤ a) (a8 : a ≤ 15)
    (B : 3 ≤ b) (C : 2 ≤ c) (c8 : c ≤ 9)
    (size : a+b+c+l.sum = 42) (order : c ≤ b) (limit : ∀ i ∈ l, i ≤ c)
    (space4 : 20 ≤ min 4 a + (min 4 b + (min 4 c + space 4 l))) :
    Carve (columnShape (a::b::c::l)) 3 := by
  let j := 11-(min 4 (c-2)+space 4 l)
  let k := max (c-5) (11-j-space 4 l)
  have H : ∀ i ∈ l, i ≤ 9 := fun i hi => (limit i hi).trans (by omega)
  have cap := debt_space (d:=4) H
  have cut : c-5+debt l ≤ 11 := by
    by_cases small : c ≤ 5
    · rw [debt_zero (fun i hi=>by have := limit i hi;omega)]
      omega
    have := debt_le (l:=c::l) (by simp only [List.forall_mem_cons]; exact ⟨by omega,H⟩)
    rw [show debt (c::l) = c-5+debt l from rfl, List.sum_cons] at this
    omega
  have room : j ≤ min 4 (b-3) := by dsimp [j];omega
  have room2 : k ≤ min 4 (c-2) := by dsimp [k,j];omega
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=4) (l:=l) H (k:=11-j-k)
    (by dsimp [k,j];omega) (by dsimp [k,j];omega)
  have R : Cut.RegularCyclicShape 6
      (columnShape ((a-10)::(b-j)::(c-k)::L.map Prod.fst)) := by
    have H := reserve_pair (by dsimp [j];omega : 3 ≤ b-j) (by dsimp [k];omega : 2 ≤ c-k)
      ((a-10)::L.map Prod.fst)
    have E : ((a-10)::(b-j)::(c-k)::L.map Prod.fst).Perm
        ((b-j)::(c-k)::(a-10)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,c-k]) (l₂:=L.map Prod.fst) (a:=a-10) |>.symm
    rwa [perm_shape E]
  refine ⟨4,(a-10,10)::(b-j,j)::(c-k,k)::L,j::k::L.map Prod.snd,by decide,by decide,?_,
    R,keep_thin (l:=(c-k)::L.map Prod.fst) (Or.inl (by omega)) (by simp only [List.forall_mem_cons];exact ⟨by dsimp [k];omega,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 10 ≤ a),
      Nat.sub_add_cancel (by omega : j ≤ b),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ c)]
  · rw [List.sum_cons,List.sum_cons,mass]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨room.trans (min_le_left ..),room2.trans (min_le_left ..),cap⟩

theorem space_bound {x : ℕ} {l : List ℕ} (H : x ∈ l) :
    x + space 4 l ≤ l.sum + 4 := by
  induction l with
  | nil => simp at H
  | cons a l ih =>
    change x+(min 4 a+space 4 l) ≤ a+l.sum+4
    rcases List.mem_cons.mp H with rfl|h
    · have P := Nine.clip_le l 4
      change space 4 l ≤ l.sum at P
      omega
    have := ih h
    omega

theorem cube_three_carve {l : List ℕ} (mass : l.sum = 12) (room : 8 ≤ space 4 l) :
    SixCarve (columnShape (10::10::10::l)) 3 := by
  have limit : ∀ i ∈ l, i ≤ 8 := fun i hi => by have := space_bound hi;omega
  have D := Six.debt_eight limit
  have R : 8 ≤ Six.space 4 l := room
  obtain ⟨L,eq,m,cap,h⟩ := Six.pack (d:=4) (l:=l)
    (fun i hi=>(limit i hi).trans (by decide)) (k:=3) (by omega) (by omega)
  have reg : Cut.RegularCyclicShape 6
      (columnShape (0::6::6::L.map Prod.fst)) := by
    have E : (0::6::6::L.map Prod.fst).Perm
        (6::6::0::L.map Prod.fst) :=
      List.perm_middle (l₁:=[6,6]) (l₂:=L.map Prod.fst) (a:=0) |>.symm
    rw [perm_shape E]
    exact reserve_pair (by decide) (by decide) _
  refine ⟨4,(0,10)::(6,4)::(6,4)::L,4::4::L.map Prod.snd,by decide,by decide,?_,
    reg,six_inn ?_,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq]
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,h⟩
  · rw [List.sum_cons,List.sum_cons,m]
  simp only [List.forall_mem_cons]
  exact ⟨le_rfl,le_rfl,cap⟩

#print axioms cube_three_carve
#print axioms tall_three_carve
#print axioms short_three_carve
#print axioms wide_three_carve
end
end KiwiLean.S0047.FiniteCore.Eight
