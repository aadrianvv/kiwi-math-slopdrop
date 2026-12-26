import KiwiLean.S0047.FiniteNineCarve

/-! Reserve the first two ordinary columns for the regular inner shape.
All other columns can be trimmed independently up to the band quota. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

theorem tail_pack {d k x y : ℕ} {l : List ℕ}
    (X : 3 ≤ x) (Y : 2 ≤ y)
    (bound : ∀ i ∈ x::y::l, i ≤ 8+d)
    (cut : debt (x::y::l) ≤ k)
    (room : k ≤ min d (x-3) + min d (y-2) + space d l) :
    ∃ L : List (ℕ×ℕ), L.map (fun p=>p.1+p.2) = x::y::l ∧
      (L.map Prod.snd).sum = k ∧ (∀ j ∈ L.map Prod.snd,j ≤ d) ∧
      (∀ j ∈ L.map Prod.fst,j ≤ 8) ∧
      ∀ p : List ℕ, Cut.RegularCyclicShape 7 (columnShape (p ++ L.map Prod.fst)) := by
  simp only [List.forall_mem_cons] at bound
  change x-8+(y-8+debt l) ≤ k at cut
  have cap := debt_space (d:=d) bound.2.2
  let i := max (x-8) (k-(min d (y-2)+space d l))
  let j := max (y-8) (k-i-space d l)
  have hi : i ≤ min d (x-3) := by dsimp [i];omega
  have hj : j ≤ min d (y-2) := by dsimp [i,j];omega
  obtain ⟨L,eq,mass,limit,t⟩ := pack (d:=d) (l:=l) bound.2.2 (k:=k-i-j)
    (by dsimp [i,j];omega) (by dsimp [i,j];omega)
  refine ⟨(x-i,i)::(y-j,j)::L,?_,?_,?_,?_,?_⟩
  · simp only [List.map_cons,eq,Nat.sub_add_cancel (by omega : i ≤ x),Nat.sub_add_cancel (by omega : j ≤ y)]
  · change i+(j+(L.map Prod.snd).sum) = k
    rw [mass]
    dsimp [i,j]
    omega
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨hi.trans (min_le_left ..),hj.trans (min_le_left ..),limit⟩
  · simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by dsimp [i];omega,by dsimp [j];omega,t⟩
  intro p
  let v := (x-i)::(y-j)::L.map Prod.fst
  have H (r : ℕ) : (columnShape (p++v)).rowLen r ≥ (columnShape v).rowLen r := by
    rw [columnShape_rowLen,columnShape_rowLen,List.countP_append]
    omega
  change Cut.RegularCyclicShape 7 (columnShape (p++v))
  have A : 2 ≤ (columnShape (p++v)).rowLen 1 := by
    apply le_trans _ (H 1)
    simp only [v,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have B : 0 < (columnShape (p++v)).rowLen 2 := by
    apply lt_of_lt_of_le _ (H 2)
    simp only [v,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
    split_ifs <;>omega
  have := (columnShape (p++v)).rowLen_anti 0 1 (by decide)
  exact ⟨mem_iff_lt_rowLen.mpr B,mem_iff_lt_rowLen.mpr (by omega),Or.inl (mem_iff_lt_rowLen.mpr A)⟩

theorem clear_tail {l : List ℕ} (limit : ∀ i ∈ l, i ≤ 8) :
    (columnShape l).rowLen 8 ≤ 1 := by
  rw [columnShape_rowLen]
  have E : l.countP (fun n => decide (8 < n)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    simp [limit i hi]
  omega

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

#print axioms tail_pack
#print axioms space_bound
end
end KiwiLean.S0047.FiniteCore.Nine.Four
