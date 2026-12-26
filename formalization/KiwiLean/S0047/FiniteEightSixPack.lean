import KiwiLean.S0047.FiniteTwistScheme

/-! Trim independently in each ordinary band column. The upper
quota controls band heights, while the lower quota keeps the
remaining column at height at most six. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Six
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR
set_option maxHeartbeats 1500000

def debt (l : List ℕ) := (l.map (· - 6)).sum

def space (d : ℕ) (l : List ℕ) := (l.map (min d)).sum

theorem debt_zero {l : List ℕ} (H : ∀ i ∈ l, i ≤ 6) : debt l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show debt (x::l) = x-6+debt l from rfl,ih (fun i hi=>H i (by simp [hi]))]
    have := H x (by simp)
    omega

theorem debt_le {l : List ℕ} (H : ∀ i ∈ l, i ≤ 9) : 3*debt l ≤ l.sum := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have := H x (by simp)
    have := ih (fun i hi=>H i (by simp [hi]))
    rw [show debt (x::l) = x-6+debt l from rfl,List.sum_cons]
    omega

theorem debt_space {d : ℕ} {l : List ℕ} (h : ∀ i ∈ l, i ≤ 6+d) : debt l ≤ space d l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have := h x (by simp)
    change x-6+debt l ≤ min d x+space d l
    exact Nat.add_le_add (by omega) (ih (fun i hi => h i (by simp [hi])))

theorem pack {d k : ℕ} {l : List ℕ} (h : ∀ i ∈ l, i ≤ 6+d)
    (low : debt l ≤ k) (high : k ≤ space d l) :
    ∃ L : List (ℕ×ℕ), L.map (fun p=>p.1+p.2) = l ∧
      (L.map Prod.snd).sum = k ∧ (∀ j ∈ L.map Prod.snd,j ≤ d) ∧
      (∀ j ∈ L.map Prod.fst,j ≤ 6) := by
  induction l generalizing k with
  | nil =>
    change k ≤ 0 at high
    exact ⟨[],rfl,by rw [show k = 0 by omega];rfl,by simp,by simp⟩
  | cons x l ih =>
    have H := h x (by simp)
    have h' := fun i hi => h i (List.mem_cons_of_mem x hi)
    have ok := debt_space h'
    change x-6+debt l ≤ k at low
    change k ≤ min d x+space d l at high
    let a := max (x-6) (k-space d l)
    have le : a ≤ min d x := by dsimp [a];omega
    have le' : a ≤ k := by dsimp [a];omega
    obtain ⟨L,eq,mass,limit,tall⟩ := ih h' (k:=k-a) (by dsimp [a];omega) (by dsimp [a];omega)
    refine ⟨(x-a,a)::L,?_,?_,?_,?_⟩
    · simp [eq,Nat.sub_add_cancel (by omega : a ≤ x)]
    · simp [mass,Nat.add_sub_of_le le']
    · simp only [List.map_cons,List.forall_mem_cons]
      exact ⟨by omega,limit⟩
    simp only [List.map_cons,List.forall_mem_cons]
    exact ⟨by dsimp [a];omega,tall⟩

theorem debt_eight {l : List ℕ} (H : ∀ i ∈ l, i ≤ 8) : 4*debt l ≤ l.sum := by
  induction l with
  | nil => decide
  | cons x l ih =>
    have := H x (by simp)
    have := ih (fun i hi=>H i (by simp [hi]))
    rw [show debt (x::l) = x-6+debt l from rfl,List.sum_cons]
    omega

#print axioms pack
end
end KiwiLean.S0047.FiniteCore.Eight.Six
