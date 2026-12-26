import KiwiLean.S0047.FiniteEightCarve
/-! A direct column allocation for a band of area twenty-three. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

private theorem two_reg {a b : ℕ} (a3 : 3 ≤ a) (b2 : 2 ≤ b) (l : List ℕ) :
    Cut.RegularCyclicShape 6 (columnShape (a::b::l)) := by
  have E : 2 ≤ (columnShape (a::b::l)).rowLen 1 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have F : 0 < (columnShape (a::b::l)).rowLen 2 := by
    simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have := (columnShape (a::b::l)).rowLen_anti 0 1 (by decide)
  exact ⟨mem_iff_lt_rowLen.mpr F,mem_iff_lt_rowLen.mpr (by omega),Or.inl (mem_iff_lt_rowLen.mpr E)⟩

private theorem two_thin {a b : ℕ} {l : List ℕ} (h : a ≤ 5 ∨ b ≤ 5) (limit : ∀ i ∈ l, i ≤ 5) :
    (columnShape (a::b::l)).rowLen 5 ≤ 1 := by
  have E : l.countP (fun n => decide (5 < n)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    simp [limit i hi]
  simp only [columnShape_rowLen,List.countP_cons,decide_eq_true_eq,E]
  split_ifs <;>omega

theorem space_bound {d h : ℕ} {l : List ℕ} (dh : d ≤ h)
    (bound : ∀ i ∈ l, i ≤ h) :
    d*l.sum ≤ h*space d l := by
  induction l with
  | nil => simp [space]
  | cons i l ih =>
    have H := bound i List.mem_cons_self
    have := ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    rw [List.sum_cons,show space d (i::l) = min d i + space d l from rfl,Nat.mul_add,Nat.mul_add]
    refine Nat.add_le_add ?_ this
    rcases le_total d i with e|e
    · rw [min_eq_left e,Nat.mul_comm h]
      exact Nat.mul_le_mul_left d H
    rw [min_eq_right e]
    exact Nat.mul_le_mul_right i dh

theorem tall_carve {a b : ℕ} {l : List ℕ} (size : a+b+l.sum = 44)
    (A : 18 ≤ a) (B : 2 ≤ b) (tall : a+b ≤ 26)
    (H : ∀ i ∈ l, i ≤ 5) : Carve (columnShape (a::b::l)) 4 := by
  let j := b-5
  have room : j ≤ min 4 (b-2) := by dsimp [j];omega
  have bound := space_bound (d:=4) (by decide) H
  obtain ⟨L,eq,mass,limit,t⟩ := pack (d:=4) (l:=l) (fun i hi => (H i hi).trans (by decide))
    (k:=11-j) (by rw [debt_zero H];omega) (by omega)
  have P : a-12 ≤ 5 ∨ b-j ≤ 5 := by dsimp [j];omega
  refine ⟨4,(a-12,12)::(b-j,j)::L,j::L.map Prod.snd,by decide,by decide,?_,
    two_reg (by omega) (by omega) _,two_thin P t,rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 12 ≤ a),
      Nat.sub_add_cancel (by omega : j ≤ b)]
  · rw [List.sum_cons,mass]
    omega
  simpa only [List.forall_mem_cons] using And.intro (room.trans (min_le_left ..)) limit

theorem short_carve {a b c : ℕ} {l : List ℕ} (A : 12 ≤ a) (a8 : a ≤ 17)
    (B : 3 ≤ b) (C : 2 ≤ c) (size : a+b+c+l.sum = 44)
    (order : c ≤ b) (limit : ∀ i ∈ l, i ≤ c) (tall : a+b ≤ 26)
    (gap : a+b ≤ 18 ∨ c ≤ 5) :
    Carve (columnShape (a::b::c::l)) 4 := by
  have c8 : c ≤ 6 := by omega
  have space4 : 11 ≤ space 4 l := by
    by_cases small : c ≤ 5
    · have := space_bound (d:=4) (h:=5) (l:=l) (by decide) (fun i hi=>(limit i hi).trans small)
      omega
    have := space_bound (d:=4) (h:=6) (l:=l) (by decide) (fun i hi=>(limit i hi).trans c8)
    omega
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

theorem eleven_carve {a b c : ℕ} {l : List ℕ} (A : a = 11)
    (B : 3 ≤ b) (b8 : b ≤ 11) (C : 2 ≤ c) (c8 : c ≤ 7)
    (size : a+b+c+l.sum = 44) (order : c ≤ b) (limit : ∀ i ∈ l, i ≤ c) :
    Carve (columnShape (a::b::c::l)) 4 := by
  have room3 : 12 ≤ min 3 (b-3)+min 3 (c-2)+space 3 l := by
    by_cases small : c ≤ 5
    · have := space_bound (d:=3) (h:=5) (l:=l) (by decide) (fun i hi=>(limit i hi).trans small)
      omega
    have := space_bound (d:=3) (h:=7) (l:=l) (by decide) (fun i hi=>(limit i hi).trans c8)
    omega
  let j := 12-(min 3 (c-2)+space 3 l)
  let k := max (c-5) (12-j-space 3 l)
  have H : ∀ i ∈ l, i ≤ 8 := fun i hi => (limit i hi).trans (by omega)
  have cap := debt_space (d:=3) H
  have cut : c-5+debt l ≤ 12 := by
    by_cases small : c ≤ 5
    · rw [debt_zero (fun i hi=>by have := limit i hi;omega)]
      omega
    have := debt_le (l:=c::l) (by simp only [List.forall_mem_cons]; exact ⟨by omega,fun i hi => (H i hi).trans (by decide)⟩)
    rw [show debt (c::l) = c-5+debt l from rfl, List.sum_cons] at this
    omega
  have room : j ≤ min 3 (b-3) := by dsimp [j];omega
  have room2 : k ≤ min 3 (c-2) := by dsimp [k,j];omega
  obtain ⟨L,eq,mass,cap,h⟩ := pack (d:=3) (l:=l) H (k:=12-j-k)
    (by dsimp [k,j];omega) (by dsimp [k,j];omega)
  have R : Cut.RegularCyclicShape 6
      (columnShape ((a-11)::(b-j)::(c-k)::L.map Prod.fst)) := by
    have H := two_reg (by dsimp [j];omega : 3 ≤ b-j) (by dsimp [k];omega : 2 ≤ c-k)
      ((a-11)::L.map Prod.fst)
    have E : ((a-11)::(b-j)::(c-k)::L.map Prod.fst).Perm
        ((b-j)::(c-k)::(a-11)::L.map Prod.fst) :=
      List.perm_middle (l₁:=[b-j,c-k]) (l₂:=L.map Prod.fst) (a:=a-11) |>.symm
    rwa [perm_shape E]
  refine ⟨3,(a-11,11)::(b-j,j)::(c-k,k)::L,j::k::L.map Prod.snd,by decide,by decide,?_,
    R,two_thin (l:=(c-k)::L.map Prod.fst) (Or.inl (by omega)) (by simp only [List.forall_mem_cons];exact ⟨by dsimp [k];omega,h⟩),rfl,?_,?_⟩
  · simp only [out,List.map_cons,eq,Nat.sub_add_cancel (by omega : 11 ≤ a),
      Nat.sub_add_cancel (by omega : j ≤ b),Nat.sub_add_cancel (by dsimp [k];omega : k ≤ c)]
  · rw [List.sum_cons,List.sum_cons,mass]
    omega
  simp only [List.forall_mem_cons]
  exact ⟨room.trans (min_le_left ..),room2.trans (min_le_left ..),cap⟩

#print axioms tall_carve
#print axioms short_carve
#print axioms eleven_carve
end
end KiwiLean.S0047.FiniteCore.Eight.Four
